import LeanNginx.SpecServe
import LeanNginx.SpecConfig
import LeanNginx.Access
/-!
# Specification of `allow` / `deny` (nginx's `ngx_http_access_module`)

nginx-tests: `access.t`, `access_log` (not the log part), `http_error_page.t` (403 pages).

1. CIDR matching: the mask comparison nginx makes is "same first `len` bits" (`cidrMatch_iff_bits`,
   `cidrMatch_iff_div`), with IPv4/IPv6 vectors.
2. The decision: the first matching rule decides, no match lets the client through
   (`firstMatch_spec`, `accessDenied_iff`); the list in force is the nearest level's
   (`effective_access`); `deny all` with no `allow` before it refuses everybody.
3. Routing: a refused client gets 403 before `auth_basic` and before any file is looked at
   (`routeAuth_access_denied`); content is only ever handed out by a hop whose location lets the
   client through, across internal redirects and `error_page` (`serveRequest_content_access`);
   a `try_files` entry into a location that refuses the client is a redirect made without a
   `stat` (`route_tryFiles_denied`), so the answer does not depend on whether the file exists.
4. Configuration: `allow`/`deny` append one rule in text order (`elabSetting_allow`,
   `elabSetting_deny`); invalid addresses are refused; vectors over whole configurations.
-/

set_option linter.unusedSimpArgs false

namespace LeanNginx.Spec
open LeanNginx LeanNginx.Proofs

/-! ## 1. CIDR matching -/

/-- The bits of the prefix mask: bit `i` is set exactly for the top `len` bits of a `w`-bit
address (`w - len ≤ i < w`). -/
theorem prefixMask_testBit (w len i : Nat) (hl : len ≤ w) :
    (prefixMask w len).testBit i = (decide (w - len ≤ i) && decide (i < w)) := by
  unfold prefixMask
  rw [Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one]
  by_cases h : w - len ≤ i
  · have : (i - (w - len) < len) = (i < w) := by apply propext; omega
    simp [h, this]
  · simp [h]

/-- **The mask comparison is "same first `len` bits".** For every network, prefix length
`len ≤ w` and address: `cidrMatch` (nginx's `(addr & mask) == (net & mask)`) holds exactly when
the address and the network have the same bit at every position among the top `len` bits of a
`w`-bit address. -/
theorem cidrMatch_iff_bits (w net len a : Nat) (hl : len ≤ w) :
    cidrMatch w net len a = true ↔ ∀ i, w - len ≤ i → i < w → a.testBit i = net.testBit i := by
  unfold cidrMatch
  simp only [beq_iff_eq]
  constructor
  · intro h i h1 h2
    have := congrArg (fun x => x.testBit i) h
    simp only [Nat.testBit_and, prefixMask_testBit _ _ _ hl] at this
    simpa [h1, h2] using this
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, Nat.testBit_and, prefixMask_testBit _ _ _ hl]
    by_cases h1 : w - len ≤ i
    · by_cases h2 : i < w
      · simp [h1, h2, h i h1 h2]
      · simp [h1, h2]
    · simp [h1]

/-- **The mask comparison is "in the prefix".** For `w`-bit addresses (`a`, `net < 2^w`) and
`len ≤ w`: `cidrMatch` holds exactly when the address and the network are equal once their low
`w - len` bits are dropped. -/
theorem cidrMatch_iff_div (w net len a : Nat) (hl : len ≤ w) (ha : a < 2 ^ w) (hn : net < 2 ^ w) :
    cidrMatch w net len a = true ↔ a / 2 ^ (w - len) = net / 2 ^ (w - len) := by
  rw [cidrMatch_iff_bits _ _ _ _ hl]
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_div_two_pow, Nat.testBit_div_two_pow]
    by_cases hj : j + (w - len) < w
    · exact h _ (by omega) hj
    · have hw : 2 ^ w ≤ 2 ^ (j + (w - len)) := Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha hw),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hn hw)]
  · intro h i h1 _
    have := congrArg (fun x => x.testBit (i - (w - len))) h
    simp only [Nat.testBit_div_two_pow] at this
    rwa [Nat.sub_add_cancel h1] at this

/-- A rule's address part matches by family: `all` everyone, an IPv4 (IPv6) network exactly the
IPv4 (IPv6) clients whose address `cidrMatch`es it, `unix:` nobody on TCP. -/
theorem matches_spec (n l a : Nat) (c : ClientAddr) :
    AccessAddr.all.matches c = true ∧ AccessAddr.unix.matches c = false ∧
    (AccessAddr.v4 n l).matches (.v4 a) = cidrMatch 32 n l a ∧
    (AccessAddr.v6 n l).matches (.v6 a) = cidrMatch 128 n l a ∧
    (AccessAddr.v4 n l).matches (.v6 a) = false ∧ (AccessAddr.v6 n l).matches (.v4 a) = false ∧
    (AccessAddr.v4 n l).matches .unknown = false ∧ (AccessAddr.v6 n l).matches .unknown = false := by
  cases c <;> simp [AccessAddr.matches]

/-- The prefix length a parsed rule carries is at most the address width (so
`cidrMatch_iff_bits` applies to every parsed rule). -/
theorem parseAccessAddr_len (b : Bytes) (r : AccessAddr) (w : Bool)
    (h : parseAccessAddr b = some (r, w)) :
    (∀ n l, r = .v4 n l → l ≤ 32) ∧ (∀ n l, r = .v6 n l → l ≤ 128) := by
  unfold parseAccessAddr at h
  repeat' split at h
  all_goals
    simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h
  all_goals
    first
    | (obtain ⟨rfl, -⟩ := h; refine ⟨?_, ?_⟩ <;> intro n l hr <;> cases hr <;> omega)
    | (cases h)

/-- Address parsing vectors (nginx's `ngx_ptocidr` forms): IPv4, IPv6 with `::`, an embedded
IPv4 tail, prefixes, host bits set (masked, flagged for the warning), `all`, `unix:`; and what is
refused: a prefix too long, a short or long dotted quad, a part over 255, an empty prefix, two
`::`, nine groups, a zone index, a wrong-case `all`. -/
theorem vector_parse_access :
    parseAccessAddr b!"10.0.0.0/8" = some (.v4 0x0a000000 8, false) ∧
    parseAccessAddr b!"127.0.0.1" = some (.v4 0x7f000001 32, false) ∧
    parseAccessAddr b!"192.168.1.5/24" = some (.v4 0xc0a80100 24, true) ∧
    parseAccessAddr b!"0.0.0.0/0" = some (.v4 0 0, false) ∧
    parseAccessAddr b!"::1" = some (.v6 1 128, false) ∧
    parseAccessAddr b!"::" = some (.v6 0 128, false) ∧
    parseAccessAddr b!"2001:db8::/32" = some (.v6 0x20010db8000000000000000000000000 32, false) ∧
    parseAccessAddr b!"2001:DB8:0:0:0:0:0:1" = some (.v6 0x20010db8000000000000000000000001 128, false) ∧
    parseAccessAddr b!"fe80::1:2/64" = some (.v6 0xfe800000000000000000000000000000 64, true) ∧
    parseAccessAddr b!"::ffff:1.2.3.4" = some (.v6 0xffff01020304 128, false) ∧
    parseAccessAddr b!"1::" = some (.v6 0x00010000000000000000000000000000 128, false) ∧
    parseAccessAddr b!"all" = some (.all, false) ∧
    parseAccessAddr b!"unix:" = some (.unix, false) ∧
    parseAccessAddr b!"10.0.0.0/33" = none ∧
    parseAccessAddr b!"1.2.3" = none ∧
    parseAccessAddr b!"1.2.3.4.5" = none ∧
    parseAccessAddr b!"256.1.1.1" = none ∧
    parseAccessAddr b!"1..2.3" = none ∧
    parseAccessAddr b!"1.2.3.4/" = none ∧
    parseAccessAddr b!"::1/129" = none ∧
    parseAccessAddr b!"1::2::3" = none ∧
    parseAccessAddr b!"1:2:3:4:5:6:7:8:9" = none ∧
    parseAccessAddr b!"1:2:3:4:5:6:7::8" = none ∧
    parseAccessAddr b!"1:" = none ∧
    parseAccessAddr b!":::" = none ∧
    parseAccessAddr b!"fe80::1%eth0" = none ∧
    parseAccessAddr b!"12345::" = none ∧
    parseAccessAddr b!"ALL" = none ∧
    parseAccessAddr b!"" = none := by
  decide +kernel

/-- CIDR matching vectors: an IPv4 `/8`, `/32`, `/0`, and an IPv6 `/32`, `/128`, `/0`, each with
an address inside and one just outside. -/
theorem vector_cidr :
    cidrMatch 32 0x0a000000 8 0x0affffff = true ∧ cidrMatch 32 0x0a000000 8 0x0b000000 = false ∧
    cidrMatch 32 0x7f000001 32 0x7f000001 = true ∧ cidrMatch 32 0x7f000001 32 0x7f000002 = false ∧
    cidrMatch 32 0 0 0xffffffff = true ∧
    cidrMatch 32 0xc0a80100 23 0xc0a801ff = true ∧ cidrMatch 32 0xc0a80000 23 0xc0a80200 = false ∧
    cidrMatch 128 0x20010db8000000000000000000000000 32 0x20010db8ffffffffffffffffffffffff = true ∧
    cidrMatch 128 0x20010db8000000000000000000000000 32 0x20010db9000000000000000000000000 = false ∧
    cidrMatch 128 1 128 1 = true ∧ cidrMatch 128 1 128 0x10000000000000000000000000000001 = false ∧
    cidrMatch 128 0 0 0xffffffffffffffffffffffffffffffff = true := by
  decide +kernel

/-! ## 2. The decision: first matching rule, default allow -/

/-- **`firstMatch` is the first matching rule.** It returns `r` exactly when the list is
`pre ++ r :: post` with `r` matching and no rule of `pre` matching. -/
theorem firstMatch_spec (c : ClientAddr) (rules : List AccessRule) (r : AccessRule) :
    firstMatch c rules = some r ↔
      ∃ pre post, rules = pre ++ r :: post ∧ r.addr.matches c = true ∧
        ∀ r' ∈ pre, r'.addr.matches c = false := by
  induction rules with
  | nil => simp [firstMatch]
  | cons x xs ih =>
    unfold firstMatch
    by_cases hx : x.addr.matches c = true
    · simp only [hx, ite_true, Option.some.injEq]
      constructor
      · intro h; subst h; exact ⟨[], xs, rfl, hx, by simp⟩
      · rintro ⟨pre, post, heq, hr, hpre⟩
        cases pre with
        | nil => simp at heq; exact heq.1
        | cons y ys =>
          simp only [List.cons_append, List.cons.injEq] at heq
          rw [← heq.1] at hpre
          have := hpre x (by simp)
          rw [hx] at this; cases this
    · have hx' : x.addr.matches c = false := by simpa using hx
      simp only [hx', Bool.false_eq_true, ite_false]
      rw [ih]
      constructor
      · rintro ⟨pre, post, heq, hr, hpre⟩
        refine ⟨x :: pre, post, by simp [heq], hr, ?_⟩
        intro r' hr'
        simp only [List.mem_cons] at hr'
        rcases hr' with rfl | hr'
        · exact hx'
        · exact hpre r' hr'
      · rintro ⟨pre, post, heq, hr, hpre⟩
        cases pre with
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at heq
          rw [heq.1] at hx'; rw [hx'] at hr; cases hr
        | cons y ys =>
          simp only [List.cons_append, List.cons.injEq] at heq
          refine ⟨ys, post, heq.2, hr, fun r' h => hpre r' (by simp [h])⟩

/-- `firstMatch` finds nothing exactly when no rule matches. -/
theorem firstMatch_none (c : ClientAddr) (rules : List AccessRule) :
    firstMatch c rules = none ↔ ∀ r ∈ rules, r.addr.matches c = false := by
  induction rules with
  | nil => simp [firstMatch]
  | cons x xs ih =>
    unfold firstMatch
    by_cases hx : x.addr.matches c = true
    · simp [hx]
    · have hx' : x.addr.matches c = false := by simpa using hx
      simp [hx', ih]

/-- **The decision is the first matching rule's, and "allow" when none matches** (nginx:
`NGX_DECLINED`), checked on `accessView` of the client (an IPv4-mapped IPv6 client is checked as
IPv4 when the list has IPv4 rules or `all`). -/
theorem accessAllowed_spec (rules : List AccessRule) (c : ClientAddr) :
    accessAllowed rules c =
      match firstMatch (accessView rules c) rules with
      | some r => r.allow
      | none => true := rfl

/-- **A client is refused exactly when the first rule of the effective list that matches it is a
`deny`.** -/
theorem accessDenied_iff (eff : Settings) (c : ClientAddr) :
    accessDenied eff c = true ↔
      ∃ pre r post, eff.access.getD [] = pre ++ r :: post ∧ r.allow = false ∧
        r.addr.matches (accessView (eff.access.getD []) c) = true ∧
        ∀ r' ∈ pre, r'.addr.matches (accessView (eff.access.getD []) c) = false := by
  unfold accessDenied accessAllowed
  cases hf : firstMatch (accessView (eff.access.getD []) c) (eff.access.getD []) with
  | none =>
    simp only [Bool.not_true, Bool.false_eq_true, false_iff, not_exists, not_and]
    intro pre r post heq _ hm _
    have := (firstMatch_none _ _).mp hf r (by rw [heq]; simp)
    rw [hm] at this; cases this
  | some r =>
    obtain ⟨pre, post, heq, hm, hpre⟩ := (firstMatch_spec _ _ _).mp hf
    simp only [Bool.not_eq_eq_eq_not, Bool.not_true]
    constructor
    · intro hr; exact ⟨pre, r, post, heq, hr, hm, hpre⟩
    · rintro ⟨pre', r', post', heq', hr', hm', hpre'⟩
      have : firstMatch (accessView (eff.access.getD []) c) (eff.access.getD []) = some r' :=
        (firstMatch_spec _ _ _).mpr ⟨pre', post', heq', hm', hpre'⟩
      rw [hf] at this; cases this; exact hr'

/-- No rules (at any level): nobody is refused. -/
theorem accessDenied_none (eff : Settings) (c : ClientAddr) (h : eff.access = none) :
    accessDenied eff c = false := by
  simp [accessDenied, accessAllowed, h, firstMatch]

/-- **The list in force is the nearest level's, whole** (nginx's merge of the access module): the
location's rules if it has any, else the server's, else `http`'s. A level with any `allow`/`deny`
replaces the inherited list, it does not extend it. -/
theorem effective_access (h : HttpConf) (sv : Server) (l : Location) :
    (effective h sv l).access = (l.s.access <|> sv.s.access <|> h.s.access) := rfl

/-- The first matching rule lies before or at a rule that matches everyone. -/
theorem firstMatch_before_all (c : ClientAddr) (x : AccessRule) (hx : x.addr = .all) :
    ∀ (pre post : List AccessRule) r, firstMatch c (pre ++ x :: post) = some r → r ∈ pre ∨ r = x
  | [], post, r, h => by
    simp [firstMatch, hx, AccessAddr.matches] at h; exact Or.inr h.symm
  | y :: ys, post, r, h => by
    simp only [List.cons_append, firstMatch] at h
    split at h
    · simp at h; subst h; simp
    · rcases firstMatch_before_all c x hx ys post r h with h1 | h1
      · exact Or.inl (by simp [h1])
      · exact Or.inr h1

/-- **`deny all` with no `allow` before it refuses every client**, whatever its address. -/
theorem accessDenied_deny_all (eff : Settings) (pre post : List AccessRule)
    (heq : eff.access = some (pre ++ ⟨false, .all⟩ :: post)) (hpre : ∀ r ∈ pre, r.allow = false)
    (c : ClientAddr) : accessDenied eff c = true := by
  unfold accessDenied accessAllowed
  rw [heq]
  simp only [Option.getD_some]
  cases hf : firstMatch (accessView (pre ++ ⟨false, .all⟩ :: post) c) (pre ++ ⟨false, .all⟩ :: post) with
  | none =>
    have := (firstMatch_none _ _).mp hf ⟨false, .all⟩ (by simp)
    simp [AccessAddr.matches] at this
  | some r =>
    rcases firstMatch_before_all _ ⟨false, .all⟩ rfl pre post r hf with h1 | h1
    · simp [hpre r h1]
    · subst h1; rfl

/-- How the client is seen: IPv4 and unknown clients as they are; an IPv6 client as its IPv4
address exactly when it is IPv4-mapped and the list has an IPv4 rule or `all`. -/
theorem accessView_spec (rules : List AccessRule) (a : Nat) :
    accessView rules (.v4 a) = .v4 a ∧ accessView rules .unknown = .unknown ∧
    accessView rules (.v6 a) =
      (if isV4Mapped a = true ∧ rules.any AccessRule.v4Side = true then .v4 (a % 2 ^ 32) else .v6 a) := by
  refine ⟨rfl, rfl, ?_⟩
  simp only [accessView]
  by_cases h1 : isV4Mapped a = true <;> by_cases h2 : rules.any AccessRule.v4Side = true <;> simp [h1, h2]

/-- Rules of the vectors. -/
def tAllow (a : AccessAddr) : AccessRule := ⟨true, a⟩
def tDeny (a : AccessAddr) : AccessRule := ⟨false, a⟩

/-- Decision vectors: `allow 127.0.0.1; deny all;` lets 127.0.0.1 in and refuses 10.0.0.1, an
IPv6 client, and a client of unknown address; the IPv4-mapped `::ffff:127.0.0.1` is checked as
127.0.0.1; with IPv6 rules only, the mapped address is checked as IPv6; the first match wins
(`deny 10.1.0.0/16; allow 10.0.0.0/8;`); no match lets the client in; `deny 1.2.3.4` alone lets
an unknown address in. -/
theorem vector_access_decision :
    accessAllowed [tAllow (.v4 0x7f000001 32), tDeny .all] (.v4 0x7f000001) = true ∧
    accessAllowed [tAllow (.v4 0x7f000001 32), tDeny .all] (.v4 0x0a000001) = false ∧
    accessAllowed [tAllow (.v4 0x7f000001 32), tDeny .all] (.v6 1) = false ∧
    accessAllowed [tAllow (.v4 0x7f000001 32), tDeny .all] .unknown = false ∧
    accessAllowed [tAllow (.v4 0x7f000001 32), tDeny .all] (.v6 0xffff7f000001) = true ∧
    accessAllowed [tAllow (.v4 0x7f000001 32), tDeny .all] (.v6 0xffff0a000001) = false ∧
    accessAllowed [tDeny (.v6 0xffff00000000 96)] (.v6 0xffff7f000001) = false ∧
    accessAllowed [tDeny (.v6 0xffff00000000 96)] (.v4 0x7f000001) = true ∧
    accessAllowed [tAllow (.v6 1 128), tDeny .all] (.v6 1) = true ∧
    accessAllowed [tAllow (.v6 1 128), tDeny .all] (.v4 0x7f000001) = false ∧
    accessAllowed [tDeny (.v4 0x0a010000 16), tAllow (.v4 0x0a000000 8)] (.v4 0x0a010203) = false ∧
    accessAllowed [tDeny (.v4 0x0a010000 16), tAllow (.v4 0x0a000000 8)] (.v4 0x0a020203) = true ∧
    accessAllowed [tDeny (.v4 0x0a010000 16), tAllow (.v4 0x0a000000 8)] (.v4 0x0b000000) = true ∧
    accessAllowed [tDeny (.v4 0x01020304 32)] .unknown = true ∧
    accessAllowed [tDeny .unix] (.v4 0x7f000001) = true ∧
    accessAllowed [] (.v4 0x7f000001) = true := by
  decide +kernel

/-! ## 3. Routing: 403 before anything else, across internal redirects -/

/-- **A refused client gets 403 without a `stat`, whatever its credentials.** For every
configuration, request, credentials and file system: when no `return` answers first and the
location's effective `allow`/`deny` refuse the client, the answer is 403, the same for every file
system (the routing program is `.done`: nothing is looked at). -/
theorem routeAuth_access_403 (h : HttpConf) (sv : Server) (req : Request) (v : Vars) (np : NPath)
    (users : Bytes → List (Bytes × Bytes)) (authz : Option Bytes) (o : Bytes → Option Kind)
    (hs : sv.ret = none)
    (hl : ((selectLocation sv.locations np.uri).getD defaultLocation).ret = none)
    (ha : accessDenied (effective h sv ((selectLocation sv.locations np.uri).getD defaultLocation))
      v.client = true) :
    routeAuth h sv req v np users authz = .done (.error 403) ∧
      (routeAuth h sv req v np users authz).run o = .error 403 := by
  rw [routeAuth_access_denied h sv req v np users authz hs hl ha]
  exact ⟨rfl, rfl⟩

/-- **Content only from a location that lets the client in, over the whole loop.** If the loop's
answer hands out content (a file, a listing, a proxied response), it is the answer of one hop,
and that hop's location does not refuse the request's client (nor its credentials). -/
theorem serveLoop_content_access (c : ServeCtx) (o : Bytes → Option Kind) (fuel : Nat)
    (np : NPath) (q : Option Bytes) (m : Bytes) (e : Option (Nat × List (Bytes × Bytes)))
    (a : Action) (hs : ((serveLoop c fuel np q m e).run o).source = some a) :
    a.isContent = true ∧ ∃ np' q' m', (c.hop np' q' m').run o = a ∧
      accessDenied (c.eff np') c.v0.client = false ∧
      authDenied (c.eff np') c.users c.authz = false := by
  obtain ⟨hc, np₁, q₁, m₁, hhop, _⟩ := serveLoop_content_authorized c o fuel np q m e a hs
  refine ⟨hc, np₁, q₁, m₁, hhop, ?_⟩
  exact routeAuth_content_checks c.h c.sv { c.req with method := m₁, query := q₁ }
    (c.vars np₁ q₁ m₁) np₁ c.users c.authz o (by unfold ServeCtx.hop at hhop; rw [hhop]; exact hc)

/-- **End to end: no content from a location that refuses the client.** For every configuration,
request, client address, credentials and file system: if `serveRequest` hands out content, it is
what `routeAuth` gave on some hop of the request's server, for the request's own client address,
and that hop's location's `allow`/`deny` let the client through. So when the rules of a location
refuse the client, no file, listing or proxied response of that location is ever sent, whichever
internal redirects (index, `try_files`, `error_page`) lead there. -/
theorem serveRequest_content_access (h : HttpConf) (port : Nat) (req : Request)
    (vars : Server → Vars) (users : Bytes → List (Bytes × Bytes)) (o : Bytes → Option Kind)
    (a : Action) (hs : ((serveRequest h port req vars users).run o).source = some a) :
    a.isContent = true ∧ ∃ sv np' req' v', selectServer h.servers port req.host = some sv ∧
      v'.client = (vars sv).client ∧
      (routeAuth h sv req' v' np' users (header? req.headers b!"authorization")).run o = a ∧
      accessDenied (effective h sv ((selectLocation sv.locations np'.uri).getD defaultLocation))
        (vars sv).client = false := by
  unfold serveRequest at hs
  split at hs
  · simp [SStep.run, errorFinal, Final.source] at hs
  · rename_i sv hsv
    split at hs
    · simp [SStep.run, errorFinal, Final.source] at hs
    · obtain ⟨hc, np', q', m', hhop, hacc, _⟩ := serveLoop_content_access _ o _ _ _ _ _ a hs
      unfold ServeCtx.hop at hhop
      exact ⟨hc, sv, np', _, ServeCtx.vars _ np' q' m', hsv, rfl, hhop, hacc⟩

/-- **The request's own location refuses the client: nginx's 403 page.** For every
configuration, request, credentials and file system: when the server is selected, the path
normalises, no `return` answers first, `limit_req`/`limit_conn` (which nginx checks before
`allow`/`deny`) let the request through or the location has none (`gateAt … = .go`), the
location's effective `allow`/`deny` refuse the client and the location has no `error_page` for
403, the answer is the 403 error page (no extra header), whatever the file system holds and
whatever credentials were sent. -/
theorem serveRequest_access_denied (h : HttpConf) (port : Nat) (req : Request)
    (vars : Server → Vars) (users : Bytes → List (Bytes × Bytes)) (o : Bytes → Option Kind)
    (sv : Server) (np : NPath)
    (hsv : selectServer h.servers port req.host = some sv) (hnp : normalizePath req.path = some np)
    (hs : sv.ret = none)
    (hl : ((selectLocation sv.locations np.uri).getD defaultLocation).ret = none)
    (hg : gateAt (vars sv).gates
      (effective h sv ((selectLocation sv.locations np.uri).getD defaultLocation)).limitAsk maxHops = .go)
    (ha : accessDenied (effective h sv ((selectLocation sv.locations np.uri).getD defaultLocation))
      (vars sv).client = true)
    (hep : (((effective h sv ((selectLocation sv.locations np.uri).getD defaultLocation)).errorPages.getD []).lookup 403) = none) :
    (serveRequest h port req vars users).run o = errorFinal h 403 [] := by
  rw [serveRequest_loop h port req vars users sv np hsv hnp]
  have hmax : maxHops = 9 + 1 := rfl
  rw [hmax] at hg ⊢
  have hgate : (ServeCtx.gate ⟨h, sv, req, vars sv, port, users, header? req.headers b!"authorization"⟩
      np (9 + 1)) = .go := by
    unfold ServeCtx.gate ServeCtx.limits ServeCtx.eff ServeCtx.loc
    simp only [hs, hl, Option.isNone_none, Bool.and_self, ite_true]
    exact hg
  simp only [serveLoop]
  rw [if_neg (by rw [hgate]; decide)]
  rw [run_andThen]
  have hhop : (ServeCtx.hopAt ⟨h, sv, req, vars sv, port, users, header? req.headers b!"authorization"⟩
      np req.query req.method (9 + 1)) = .done (.error 403) := by
    unfold ServeCtx.hopAt
    rw [hgate]
    unfold ServeCtx.hop
    exact routeAuth_access_denied h sv _ _ np users _ hs hl ha
  rw [hhop]
  simp only [Step.run, hopOf, ServeCtx.eff, ServeCtx.loc, hep, SStep.run]
  simp [errorExtraHeaders, addFor, addHeaderCodes]

/-- **`deny all` in a location refuses every client.** For every configuration, request, client
address, credentials and file system: if a location's own rules are `deny all` preceded only by
`deny` rules (e.g. just `deny all;`), a request routed to it with no `return` answering first gets
403 — nginx's 403 page when the location has no `error_page 403`. -/
theorem serveRequest_deny_all (h : HttpConf) (port : Nat) (req : Request)
    (vars : Server → Vars) (users : Bytes → List (Bytes × Bytes)) (o : Bytes → Option Kind)
    (sv : Server) (np : NPath) (pre post : List AccessRule)
    (hsv : selectServer h.servers port req.host = some sv) (hnp : normalizePath req.path = some np)
    (hs : sv.ret = none)
    (hl : ((selectLocation sv.locations np.uri).getD defaultLocation).ret = none)
    (hg : gateAt (vars sv).gates
      (effective h sv ((selectLocation sv.locations np.uri).getD defaultLocation)).limitAsk maxHops = .go)
    (hrules : ((selectLocation sv.locations np.uri).getD defaultLocation).s.access =
      some (pre ++ ⟨false, .all⟩ :: post))
    (hpre : ∀ r ∈ pre, r.allow = false)
    (hep : (((effective h sv ((selectLocation sv.locations np.uri).getD defaultLocation)).errorPages.getD []).lookup 403) = none) :
    (∀ v : Vars, accessDenied (effective h sv ((selectLocation sv.locations np.uri).getD defaultLocation))
      v.client = true) ∧
    (serveRequest h port req vars users).run o = errorFinal h 403 [] := by
  have hall : ∀ c, accessDenied (effective h sv ((selectLocation sv.locations np.uri).getD defaultLocation)) c = true := by
    intro c
    apply accessDenied_deny_all _ pre post _ hpre
    rw [effective_access, hrules]; rfl
  exact ⟨fun v => hall v.client,
    serveRequest_access_denied h port req vars users o sv np hsv hnp hs hl hg (hall _) hep⟩

/-- **A `try_files` entry into a location that refuses the client leaks nothing.** For every
configuration, request, client and file system: when the request's location runs `try_files`
(GET/HEAD, no `return`, no `proxy_pass`) and an entry that is not the last names a path of a
*different* location whose `allow`/`deny` refuse this client, routing is an internal redirect to
that path, the same for every file system (nothing is `stat`ed, so whether the file exists does
not show); the next hop there answers 403 (`routeAuth_access_403`). -/
theorem route_tryFiles_denied (h : HttpConf) (sv : Server) (req : Request) (v : Vars) (np : NPath)
    (item r : Bytes) (rest : List Bytes) (np' : NPath) (base : Bytes) (segs : List Bytes)
    (o : Bytes → Option Kind)
    (hs : sv.ret = none)
    (hl : ((selectLocation sv.locations np.uri).getD defaultLocation).ret = none)
    (hp : ((selectLocation sv.locations np.uri).getD defaultLocation).proxy = none)
    (hm : (req.method == b!"GET" || req.method == b!"HEAD") = true)
    (htf : ((selectLocation sv.locations np.uri).getD defaultLocation).tryFiles = some (item :: r :: rest))
    (hn : normalizeDecoded (expand v item) = some np')
    (hf : fsTarget ((selectLocation sv.locations np.uri).getD defaultLocation)
      (effective h sv ((selectLocation sv.locations np.uri).getD defaultLocation)) np' = some (base, segs))
    (hother : (selectLocation sv.locations np'.uri).getD defaultLocation ≠
      (selectLocation sv.locations np.uri).getD defaultLocation)
    (hden : accessDenied (effective h sv ((selectLocation sv.locations np'.uri).getD defaultLocation))
      v.client = true) :
    (route h sv req v np).run o = .internal np' none := by
  unfold route
  simp only [hs, hl, hp, hm, Bool.not_true, Bool.false_eq_true, ite_false, htf]
  apply Proofs.tryFiles_crossLoc _ _ _ _ _ _ item r rest np' base segs hn hf
  simp [guardedLoc, hden, hother]

/-! ## 4. Configuration -/

/-- An `allow`/`deny` argument is accepted exactly when there is one argument, no block, and it
parses as an address. -/
theorem accessArg_ok (d : Directive) (r : AccessAddr) :
    accessArg d = .ok r ↔
      ∃ a w, d.args = [a] ∧ d.block = none ∧ parseAccessAddr a = some (r, w) := by
  simp only [accessArg, ebind_ok, oneArg_ok]
  constructor
  · rintro ⟨a, ⟨h1, h2⟩, h3⟩
    revert h3
    cases hp : parseAccessAddr a with
    | none => intro h; exact absurd h (ethrow_ok _ _)
    | some p =>
      obtain ⟨r', w⟩ := p
      intro h
      simp only [epure_ok] at h
      subst h
      exact ⟨a, w, h1, h2, hp⟩
  · rintro ⟨a, w, h1, h2, h3⟩
    exact ⟨a, ⟨h1, h2⟩, by simp [h3, epure_ok]⟩

/-- **`allow` appends one rule, in text order.** An `allow` directive is accepted exactly when it
has one argument that parses as an address (`parseAccessAddr`) and no block; it adds `allow` for
that address at the end of this level's list. -/
theorem elabSetting_allow (d : Directive) (s s' : Settings) :
    elabSetting .allow d s = .ok s' ↔
      ∃ a r w, d.args = [a] ∧ d.block = none ∧ parseAccessAddr a = some (r, w) ∧
        s' = { s with access := some (s.access.getD [] ++ [⟨true, r⟩]) } := by
  simp only [elabSetting, ebind_ok, epure_ok, accessArg_ok]
  constructor
  · rintro ⟨r, ⟨a, w, h1, h2, h3⟩, rfl⟩; exact ⟨a, r, w, h1, h2, h3, rfl⟩
  · rintro ⟨a, r, w, h1, h2, h3, rfl⟩; exact ⟨r, ⟨a, w, h1, h2, h3⟩, rfl⟩

/-- **`deny` appends one rule, in text order** (as `elabSetting_allow`, with `deny`). -/
theorem elabSetting_deny (d : Directive) (s s' : Settings) :
    elabSetting .deny d s = .ok s' ↔
      ∃ a r w, d.args = [a] ∧ d.block = none ∧ parseAccessAddr a = some (r, w) ∧
        s' = { s with access := some (s.access.getD [] ++ [⟨false, r⟩]) } := by
  simp only [elabSetting, ebind_ok, epure_ok, accessArg_ok]
  constructor
  · rintro ⟨r, ⟨a, w, h1, h2, h3⟩, rfl⟩; exact ⟨a, r, w, h1, h2, h3, rfl⟩
  · rintro ⟨a, r, w, h1, h2, h3, rfl⟩; exact ⟨r, ⟨a, w, h1, h2, h3⟩, rfl⟩

/-- The effective rule list of the location a path selects, in the first server of a text. -/
def accessOf (t path : Bytes) : Option (Option (List AccessRule)) :=
  (cfgOf t).bind fun c => c.http.servers.head?.map fun sv =>
    (effective c.http sv ((selectLocation sv.locations path).getD defaultLocation)).access

/-- Configuration vectors: `allow`/`deny` are accepted in `http`, `server` and `location` and
refused in `main`, inside `limit_except` (refused as a whole), with a bad address, with two
arguments or with a block; a location with rules replaces the server's list (`/a/`), one without
inherits it (`/b/`), and the rules keep their text order. A network with host bits set is
accepted with a warning. -/
theorem vector_access_config :
    elabOk b!"http { allow 10.0.0.0/8; server { deny all; location / { allow ::1; deny all; } } }" = true ∧
    elabOk b!"allow all; http { server { } }" = false ∧
    elabOk b!"http { server { location / { limit_except GET { deny all; } } } }" = false ∧
    elabOk b!"http { server { location / { allow 10.0.0.0/33; } } }" = false ∧
    elabOk b!"http { server { location / { deny 10.0.0.1 10.0.0.2; } } }" = false ∧
    elabOk b!"http { server { location / { deny all { } } } }" = false ∧
    elabOk b!"http { server { location / { deny; } } }" = false ∧
    accessOf b!"http { server { deny all; location /a/ { allow 10.0.0.0/8; } location /b/ { } } }" b!"/a/x" =
      some (some [⟨true, .v4 0x0a000000 8⟩]) ∧
    accessOf b!"http { server { deny all; location /a/ { allow 10.0.0.0/8; } location /b/ { } } }" b!"/b/x" =
      some (some [⟨false, .all⟩]) ∧
    accessOf b!"http { deny 1.2.3.4; server { location / { } } }" b!"/x" =
      some (some [⟨false, .v4 0x01020304 32⟩]) ∧
    accessOf b!"http { server { location / { allow 127.0.0.1; deny unix:; deny all; } } }" b!"/x" =
      some (some [⟨true, .v4 0x7f000001 32⟩, ⟨false, .unix⟩, ⟨false, .all⟩]) ∧
    accessOf b!"http { server { location / { } } }" b!"/x" = some none ∧
    (accessWarning b!"deny" [b!"10.1.2.3/8"]).length = 1 ∧
    (accessWarning b!"allow" [b!"2001:db8::1/32"]).length = 1 ∧
    (accessWarning b!"deny" [b!"10.0.0.0/8"]).length = 0 := by
  decide +kernel

/-! ## 5. End to end on a concrete server (nginx-tests: `access.t`) -/

/-- A server for the end-to-end vectors: `/open/` allows 127.0.0.1 only; `/closed/` inherits the
server's `deny all`; `/both/` refuses 127.0.0.1 before `auth_basic`; `= /tf` (allowed) has
`try_files /closed/$args /open/a.txt`; `/idx/` (allowed) has an index file whose path selects
`= /idx/index.html` (refused); `/c403/` (refused) has `error_page 403 /open/e.html`. -/
def tAclServer : Server :=
  { listens := [⟨none, 80, false, false⟩],
    s := { root := some b!"/w", access := some [⟨false, .all⟩] },
    locations := [
      { kind := .pre, uri := b!"/open/",
        s := { access := some [⟨true, .v4 0x7f000001 32⟩, ⟨false, .all⟩] } },
      { kind := .pre, uri := b!"/closed/" },
      { kind := .pre, uri := b!"/both/",
        s := { access := some [⟨false, .v4 0x7f000001 32⟩, ⟨true, .all⟩],
               authBasic := some (some b!"r") } },
      { kind := .exact, uri := b!"/tf", s := { access := some [⟨true, .all⟩] },
        tryFiles := some [b!"/closed/$args", b!"/open/a.txt"] },
      { kind := .pre, uri := b!"/idx/", s := { access := some [⟨true, .all⟩] } },
      { kind := .exact, uri := b!"/idx/index.html" },
      { kind := .pre, uri := b!"/c403/", s := { errorPages := some [(403, b!"/open/e.html")] } }] }

def tAclHttp : HttpConf := { servers := [tAclServer] }

/-- Every file exists. -/
def tAclFs : Bytes → Option Kind := fun p =>
  if p == b!"/w/idx" then some .dir else some (.file 5 0)

/-- The answer's status and the file it sends (if any), for client `c`. -/
def tAcl (c : ClientAddr) (path : Bytes) (q : Option Bytes) (fs : Bytes → Option Kind) : Nat × Bytes :=
  match (serveRequest tAclHttp 80 { tReq b!"GET" path with query := q } (fun _ => { tVars with client := c })
      (fun _ => [])).run fs with
  | .simple code _ _ _ => (code, [])
  | .file p _ _ _ none => (200, p)
  | .file p _ _ _ (some (code, _)) => (code, p)
  | _ => (0, [])

/-- End-to-end vectors: 127.0.0.1 gets `/open/` and 10.0.0.1 gets 403; `/closed/` is 403 for
both; `/both/` is 403 for 127.0.0.1 (not 401) and 401 for others; `try_files` into `/closed/` is
403 whether or not the file exists; an index file in a refused location is 403; `error_page 403`
sends the error page (from an allowed location) with status 403; an IPv4-mapped peer is checked
as IPv4. -/
theorem vector_access_end_to_end :
    tAcl (.v4 0x7f000001) b!"/open/a.txt" none tAclFs = (200, b!"/w/open/a.txt") ∧
    tAcl (.v4 0x0a000001) b!"/open/a.txt" none tAclFs = (403, []) ∧
    tAcl (.v6 0xffff7f000001) b!"/open/a.txt" none tAclFs = (200, b!"/w/open/a.txt") ∧
    tAcl (.v4 0x7f000001) b!"/closed/a.txt" none tAclFs = (403, []) ∧
    tAcl (.v4 0x0a000001) b!"/closed/a.txt" none tAclFs = (403, []) ∧
    tAcl (.v4 0x7f000001) b!"/both/a.txt" none tAclFs = (403, []) ∧
    tAcl (.v4 0x0a000001) b!"/both/a.txt" none tAclFs = (401, []) ∧
    tAcl (.v4 0x7f000001) b!"/tf" (some b!"a.txt") tAclFs = (403, []) ∧
    tAcl (.v4 0x7f000001) b!"/tf" (some b!"a.txt") (fun _ => none) = (403, []) ∧
    tAcl (.v4 0x7f000001) b!"/idx/" none tAclFs = (403, []) ∧
    tAcl (.v4 0x7f000001) b!"/c403/x" none tAclFs = (403, b!"/w/open/e.html") ∧
    tAcl (.v4 0x0a000001) b!"/c403/x" none tAclFs = (403, []) := by
  decide +kernel

end LeanNginx.Spec
