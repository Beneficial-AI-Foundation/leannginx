import LeanNginx.Bytes
/-!
# `allow` / `deny` (nginx's `ngx_http_access_module`), pure

A rule list is checked in order and the first rule whose address matches the client decides:
`allow` lets the request through, `deny` answers 403. When no rule matches, the request is let
through. The list in force for a location is the nearest level's (`location`, else `server`, else
`http`) that has any `allow`/`deny` at all: a level with rules replaces the inherited list
entirely (`Settings.merge`), as in nginx.

Addresses are numbers: an IPv4 address is a 32-bit number, an IPv6 address a 128-bit one (most
significant byte first, as on the wire). A rule `net/len` matches an address when the address and
`net` agree on their first `len` bits; `cidrMatch` computes that with a mask, as nginx does
(`(addr & mask) == net`), and `SpecAccess.cidrMatch_iff_bits`/`cidrMatch_iff_div` prove that the
mask comparison is exactly "same first `len` bits".

The client address is the TCP peer, handed in by the IO shell (`Main.lean`). Behind a load
balancer or reverse proxy that peer is the balancer, not the end client: `set_real_ip_from` and
`real_ip_header` are not implemented (they are refused by `nginx -t`), so rules then apply to the
balancer's address.

Like nginx (`ngx_http_access_handler`), an IPv4-mapped IPv6 client (`::ffff:a.b.c.d`, what a
dual-stack `listen [::]:80` reports for an IPv4 client) is checked as the IPv4 address `a.b.c.d`
whenever the list has an IPv4 rule or `all`; otherwise as the IPv6 address (`accessView`).

`unix:` rules are accepted and match only clients on a UNIX-domain socket; leannginx listens on
TCP only, so they never match. A client whose address the shell could not read (`unknown`) is
matched only by `all`.

Parsing (`parseAccessAddr`) is stricter than nginx's `ngx_ptocidr` in two ways, both refusals at
`nginx -t` time: every IPv4 part must be 1–3 decimal digits (nginx reads `1..2.3` as `1.0.2.3`),
and IPv6 zone indices (`fe80::1%eth0`) are refused. It accepts `255.255.255.255`, which nginx
refuses because its parser uses that value as its error marker. A network whose host bits are
set (`192.168.1.5/24`) is masked (`192.168.1.0/24`) and reported as a warning, like nginx's
"low address bits of … are meaningless".
-/
namespace LeanNginx

/-- The address part of an `allow`/`deny` rule. -/
inductive AccessAddr where
  /-- `all`: every client. -/
  | all
  /-- `unix:`: clients on a UNIX-domain socket (none here: leannginx listens on TCP only). -/
  | unix
  /-- IPv4 network `net/len` (`net < 2^32`, host bits clear, `len ≤ 32`). -/
  | v4 (net len : Nat)
  /-- IPv6 network `net/len` (`net < 2^128`, host bits clear, `len ≤ 128`). -/
  | v6 (net len : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- One `allow` (`allow = true`) or `deny` (`allow = false`) directive. -/
structure AccessRule where
  allow : Bool
  addr : AccessAddr
  deriving Repr, DecidableEq, Inhabited

/-- The client's address, as the IO shell read it from the TCP connection. -/
inductive ClientAddr where
  | v4 (a : Nat)
  | v6 (a : Nat)
  /-- The shell could not read the peer's address. -/
  | unknown
  deriving Repr, DecidableEq, Inhabited

/-! ## Matching -/

/-- The mask of a `len`-bit prefix of a `w`-bit address: `len` one bits followed by `w - len`
zero bits. -/
def prefixMask (w len : Nat) : Nat := (2 ^ len - 1) <<< (w - len)

/-- nginx's CIDR test: the address and the network, both masked, are equal. -/
def cidrMatch (w net len a : Nat) : Bool := (a &&& prefixMask w len) == (net &&& prefixMask w len)

/-- Does a rule's address part match the client? `all` matches everyone; an IPv4 (IPv6) network
matches IPv4 (IPv6) clients in it; nothing else matches. -/
def AccessAddr.matches : AccessAddr → ClientAddr → Bool
  | .all, _ => true
  | .v4 n l, .v4 a => cidrMatch 32 n l a
  | .v6 n l, .v6 a => cidrMatch 128 n l a
  | _, _ => false

/-- An IPv4-mapped IPv6 address: `::ffff:a.b.c.d` (`::ffff:0:0/96`). -/
def isV4Mapped (a : Nat) : Bool := a / 2 ^ 32 == 0xffff

/-- Rules nginx keeps in its IPv4 list: IPv4 networks and `all`. -/
def AccessRule.v4Side (r : AccessRule) : Bool :=
  match r.addr with
  | .all | .v4 .. => true
  | _ => false

/-- The address the rules are checked against: an IPv4-mapped IPv6 client is checked as its IPv4
address when the list has an IPv4 rule or `all` (nginx's `ngx_http_access_handler`). -/
def accessView (rules : List AccessRule) : ClientAddr → ClientAddr
  | .v6 a => if isV4Mapped a && rules.any AccessRule.v4Side then .v4 (a % 2 ^ 32) else .v6 a
  | c => c

/-- The first rule that matches `c`, in order. -/
def firstMatch (c : ClientAddr) : List AccessRule → Option AccessRule
  | [] => none
  | r :: rs => if r.addr.matches c then some r else firstMatch c rs

/-- The decision of a rule list: the first matching rule's (`allow` = through), and through when
no rule matches. -/
def accessAllowed (rules : List AccessRule) (c : ClientAddr) : Bool :=
  match firstMatch (accessView rules c) rules with
  | some r => r.allow
  | none => true

/-! ## Parsing (`allow 10.0.0.0/8;`, `deny 2001:db8::/32;`, `allow all;`, `deny unix:;`) -/

/-- An IPv4 part: 1–3 decimal digits, at most 255. -/
def parseOctet (b : Bytes) : Option Nat :=
  if b.length ≤ 3 then (parseNat? b).bind fun n => if n ≤ 255 then some n else none else none

/-- Dotted-quad IPv4 `a.b.c.d` as a 32-bit number. -/
def parseV4 (b : Bytes) : Option Nat :=
  match splitOnByte 46 b with
  | [p, q, r, s] =>
    match parseOctet p, parseOctet q, parseOctet r, parseOctet s with
    | some a, some b, some c, some d => some (((a * 256 + b) * 256 + c) * 256 + d)
    | _, _, _, _ => none
  | _ => none

/-- An IPv6 group: 1–4 hex digits. -/
def parseHex16 (g : Bytes) : Option Nat :=
  if g.isEmpty || 4 < g.length then none
  else g.foldl (fun acc c => acc.bind fun n => (hexVal? c).map (n * 16 + ·)) (some 0)

/-- The 16-bit groups of colon-separated parts; the last part may be a dotted IPv4 address
(two groups) when `v4Tail` is set. -/
def parseGroups (v4Tail : Bool) : List Bytes → Option (List Nat)
  | [] => some []
  | [g] =>
    match parseHex16 g with
    | some n => some [n]
    | none =>
      if v4Tail then (parseV4 g).map fun a => [a / 65536, a % 65536] else none
  | g :: gs =>
    match parseHex16 g, parseGroups v4Tail gs with
    | some n, some ns => some (n :: ns)
    | _, _ => none

/-- Split at the first `::`. -/
def splitDoubleColon : Bytes → Option (Bytes × Bytes)
  | 58 :: 58 :: rest => some ([], rest)
  | c :: rest => (splitDoubleColon rest).map fun p => (c :: p.1, p.2)
  | [] => none

/-- Digits in base `base` (bytes: 256, IPv6 groups: 65536), most significant first, as a
number. -/
def digitsVal (base : Nat) (ds : List Nat) : Nat := ds.foldl (fun n d => n * base + d) 0

/-- IPv6 text (RFC 4291 §2.2): eight groups, or fewer with one `::` standing for one or more
zero groups; the last 32 bits may be written as a dotted IPv4 address. No zone index. -/
def parseV6 (b : Bytes) : Option Nat :=
  match splitDoubleColon b with
  | none =>
    match parseGroups true (splitOnByte 58 b) with
    | some gs => if gs.length == 8 then some (digitsVal 65536 gs) else none
    | none => none
  | some (a, z) =>
    let hd := if a.isEmpty then some [] else parseGroups false (splitOnByte 58 a)
    let tl := if z.isEmpty then some [] else parseGroups true (splitOnByte 58 z)
    match hd, tl with
    | some h, some t =>
      if h.length + t.length ≤ 7 then
        some (digitsVal 65536 (h ++ List.replicate (8 - h.length - t.length) 0 ++ t))
      else none
    | _, _ => none

/-- `net/len` with `net` an address of `w` bits: the network with its host bits cleared, and
whether any were set (nginx then warns "low address bits … are meaningless"). -/
def maskNet (w net len : Nat) : Nat × Bool :=
  let m := net &&& prefixMask w len
  (m, m != net)

/-- An `allow`/`deny` argument: `all`, `unix:`, an IPv4 or IPv6 address, or `address/len`
(`len` ≤ 32 for IPv4, ≤ 128 for IPv6). The `Bool` says that host bits were set and cleared. -/
def parseAccessAddr (b : Bytes) : Option (AccessAddr × Bool) :=
  if b == b!"all" then some (.all, false)
  else if b == b!"unix:" then some (.unix, false)
  else
    let (a, len?) := splitFirst 47 b
    match parseV4 a with
    | some n =>
      match len? with
      | none => some (.v4 n 32, false)
      | some l =>
        match parseNat? l with
        | some k => if k ≤ 32 then let (m, w) := maskNet 32 n k; some (.v4 m k, w) else none
        | none => none
    | none =>
      match parseV6 a with
      | some n =>
        match len? with
        | none => some (.v6 n 128, false)
        | some l =>
          match parseNat? l with
          | some k => if k ≤ 128 then let (m, w) := maskNet 128 n k; some (.v6 m k, w) else none
          | none => none
      | none => none

end LeanNginx
