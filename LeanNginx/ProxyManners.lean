import LeanNginx.Proxy
/-!
# Proxy manners (pure): `Via`, `Max-Forwards`, `proxy_set_header`, interim responses

What the reverse proxy decides before it connects to the upstream (`proxyPlan`), and how it relays
an upstream's interim (1xx) responses (`interimWire`). Specs in `LeanNginx/SpecProxy2.lean`
(requirements R35, R36).

* **Loop protection** (RFC 9110 §7.6, §7.6.3). Every request sent upstream carries a `Via` entry
  `1.<minor> <pseudonym>` (the protocol the request was received with, and this server's
  pseudonym, chosen at random when the server starts). A request whose `Via` already names the
  pseudonym has been through this server before: it is answered with 508 (Loop Detected) instead
  of being forwarded again. `nginx -t` also refuses a `proxy_pass` to one of the server's own
  listeners (`checkSelfProxy` in `Config.lean`). `Via` is not added to responses: a reverse proxy
  is a gateway, which MAY but need not send it there (nginx does not either).
* **`Max-Forwards`** (RFC 9110 §7.6.2). An `OPTIONS` with `Max-Forwards: 0` is answered here
  (200, empty); a larger value is forwarded decremented; an invalid or repeated one is a 400.
  `TRACE` is never forwarded (`route` answers 405), so the rule for TRACE holds vacuously.
* **`proxy_set_header`** (nginx). The effective entries (inherited as a whole, like nginx) are
  expanded with the request's variables; an entry with an empty value removes the field, any
  other replaces it. `Host` falls back to the upstream's own when its value expands to nothing.
  Fields the proxy owns (`proxySetRefused`) cannot be set.
-/
namespace LeanNginx

/-! ## Variables in `proxy_set_header` values -/

/-- `expandAux` with an arbitrary variable lookup: `$name` and `${name}`; unknown variables stay
as written. -/
def expandWith (look : Bytes → Option Bytes) : Nat → Bytes → Bytes
  | 0, b => b
  | _, [] => []
  | fuel + 1, 36 :: 123 :: rest =>
    let (n, r) := takeVarName rest
    match r, look n with
    | 125 :: r', some val => val ++ expandWith look fuel r'
    | _, _ => 36 :: 123 :: expandWith look fuel rest
  | fuel + 1, 36 :: rest =>
    let (n, r) := takeVarName rest
    match look n with
    | some val => if n.isEmpty then 36 :: expandWith look fuel rest else val ++ expandWith look fuel r
    | none => 36 :: expandWith look fuel rest
  | fuel + 1, c :: rest => c :: expandWith look fuel rest

/-- nginx's `$proxy_add_x_forwarded_for`: the client's `X-Forwarded-For` values, then the client
address. -/
def addXForwardedFor (hs : List (Bytes × Bytes)) (addr : Bytes) : Bytes :=
  match headerVals hs b!"x-forwarded-for" with
  | [] => addr
  | vs => joinWith b!", " vs ++ b!", " ++ addr

/-- The variables of a `proxy_set_header` value: the proxy's own (`$proxy_host`, `$proxy_port`,
`$proxy_add_x_forwarded_for`), `$http_<name>` (the request's fields of that name joined by `, `,
empty if none), then the routing variables (`Vars.lookup`). -/
def proxyLookup (hs : List (Bytes × Bytes)) (v : Vars) (up : Upstream) (n : Bytes) : Option Bytes :=
  if n == b!"proxy_host" then some (upstreamHost up)
  else if n == b!"proxy_port" then some (decDigits up.port)
  else if n == b!"proxy_add_x_forwarded_for" then some (addXForwardedFor hs v.remoteAddr)
  else if isPrefixB b!"http_" n && n.length > 5 then
    some (joinWith b!", " (headerVals hs (httpVarField (n.drop 5))))
  else v.lookup n

def expandProxy (look : Bytes → Option Bytes) (b : Bytes) : Bytes := expandWith look (b.length + 1) b

/-! ## `proxy_set_header` entries -/

/-- The first entry per field name (`wireName`); `seen` are the names already taken. -/
def dedupSets : List Bytes → List (Bytes × Bytes) → List (Bytes × Bytes)
  | _, [] => []
  | seen, e :: es =>
    if seen.contains (wireName e.1) then dedupSets seen es else e :: dedupSets (wireName e.1 :: seen) es

/-- The entries that take effect, values expanded: none for a field the proxy owns
(`proxySetRefused`, refused by `nginx -t` as well) and one per field name (the first). -/
def usableSets (look : Bytes → Option Bytes) (sets : List (Bytes × Bytes)) : List (Bytes × Bytes) :=
  (dedupSets [] (sets.filter fun e => !proxySetRefused.contains (wireName e.1))).map
    fun e => (e.1, expandProxy look e.2)

/-- The value `proxy_set_header` gives the field `n` (lower case), expanded, if any. -/
def setValue (look : Bytes → Option Bytes) (sets : List (Bytes × Bytes)) (n : Bytes) : Option Bytes :=
  ((usableSets look sets).find? (fun e => wireName e.1 == n)).map (·.2)

/-- `Host` for the upstream: the `proxy_set_header Host` value if it expands to a valid
authority (`hostOk`: a reg-name or bracketed IPv6 literal with an optional port, RFC 9112 §3.2,
RFC 3986 §3.2, the rule the server applies to its clients' `Host`), else `dflt` (the configured
upstream's, nginx's `$proxy_host`). An empty value is not one. nginx sends whatever the value
expands to (`$http_host` can be anything the client sent, a server name can be `*.example.com`). -/
def setHost (es : List (Bytes × Bytes)) (dflt : Bytes) : Bytes :=
  match es.find? (fun e => wireName e.1 == b!"host") with
  | some (_, v) => if hostOk v then v else dflt
  | none => dflt

/-! ## `Via` -/

/-- This server's `Via` entry for a request received over HTTP/1.`minor` (RFC 9110 §7.6.3:
received-protocol, then the pseudonym as received-by). -/
def viaValue (minor : Nat) (pseudo : Bytes) : Bytes := b!"1." ++ decDigits minor ++ [32] ++ pseudo

/-- The words of a `Via` member (separated by spaces or tabs). -/
def viaWords (m : Bytes) : List Bytes :=
  (splitOnByte 32 (m.map fun c => if c == 9 then 32 else c)).filter (!·.isEmpty)

/-- Has the request been through this server: does a member of a `Via` field have the pseudonym
as one of its words? -/
def viaHas (pseudo : Bytes) (hs : List (Bytes × Bytes)) : Bool :=
  (hs.filter fun f => wireName f.1 == b!"via").any fun f =>
    (splitOnByte 44 f.2).any fun m => (viaWords m).contains pseudo

/-! ## `Max-Forwards` -/

inductive MaxFwd where
  | absent
  /-- Not a number, or more than one field. -/
  | bad
  | val (n : Nat)
  deriving Repr, DecidableEq

def maxForwards (hs : List (Bytes × Bytes)) : MaxFwd :=
  match (hs.filter fun f => wireName f.1 == b!"max-forwards").map (·.2) with
  | [] => .absent
  | [v] => match parseNat? (trimWS v) with
    | some n => .val n
    | none => .bad
  | _ => .bad

/-! ## The request to the upstream -/

/-- The proxy's own `Max-Forwards` field, if it sends one. -/
def mfFields : Option Nat → List (Bytes × Bytes)
  | some n => [(b!"Max-Forwards", decDigits n)]
  | none => []

/-- The fields sent upstream: `upstreamFields` (`Host`, `Connection: close`, `Content-Length`,
then the forwardable client fields) with `Host` from `proxy_set_header` when set, without the
client's fields that `proxy_set_header` names (and without its `Max-Forwards` when the proxy
sends its own, `mf`); then the non-empty `proxy_set_header` fields, `Max-Forwards`, and this
server's `Via` entry, after the client's own `Via` fields. -/
def proxyFields (pseudo : Bytes) (minor : Nat) (method host : Bytes) (hs : List (Bytes × Bytes))
    (bodyLen : Nat) (es : List (Bytes × Bytes)) (mf : Option Nat) : List (Bytes × Bytes) :=
  upstreamFields (setHost es host) method
    (hs.filter fun f => !(es.map fun e => wireName e.1).contains (wireName f.1) &&
      !(mf.isSome && wireName f.1 == b!"max-forwards")) bodyLen ++
  es.filter (fun e => wireName e.1 != b!"host" && !e.2.isEmpty) ++
  mfFields mf ++ [(b!"Via", viaValue minor pseudo)]

/-- What the proxy does with a request, before connecting. -/
inductive ProxyPlan where
  /-- The request's `Via` names this server: 508 (Loop Detected), nothing is forwarded. -/
  | loop
  /-- An `OPTIONS` with an invalid or repeated `Max-Forwards`: 400. -/
  | badMaxForwards
  /-- An `OPTIONS` with `Max-Forwards: 0`: answered here as the final recipient (200, empty). -/
  | options
  /-- Forward with these fields (`proxyHead`). -/
  | forward (fields : List (Bytes × Bytes))
  deriving DecidableEq

/-- The decision for a proxied request received over HTTP/1.`minor` with fields `hs` and a body
of `bodyLen` bytes, sent upstream as `method`; `host` is the upstream's default `Host`, `sets` the
effective `proxy_set_header` entries and `look` their variables (`proxyLookup`). -/
def proxyPlan (pseudo : Bytes) (minor : Nat) (method host : Bytes) (hs : List (Bytes × Bytes))
    (bodyLen : Nat) (look : Bytes → Option Bytes) (sets : List (Bytes × Bytes)) : ProxyPlan :=
  let es := usableSets look sets
  if viaHas pseudo hs then .loop
  else if method == b!"OPTIONS" then
    match maxForwards hs with
    | .absent => .forward (proxyFields pseudo minor method host hs bodyLen es none)
    | .bad => .badMaxForwards
    | .val 0 => .options
    | .val (n + 1) => .forward (proxyFields pseudo minor method host hs bodyLen es (some n))
  else .forward (proxyFields pseudo minor method host hs bodyLen es none)

/-- The request head sent upstream for a `forward` plan (HTTP/1.0); the body follows it. -/
def proxyHead (method target : Bytes) (fs : List (Bytes × Bytes)) : Bytes :=
  upstreamLine method target ++ fs.flatMap renderField ++ crlf

/-! ## Interim responses (RFC 9110 §15.2) -/

/-- What the client gets for an interim (1xx) upstream response: an HTTP/1.1 client gets its
status line and relayable fields (a proxy MUST forward 1xx); an HTTP/1.0 client gets nothing (a
server MUST NOT send 1xx to HTTP/1.0). -/
def interimWire (minor : Nat) (code : Nat) (hs : List (Bytes × Bytes)) : Bytes :=
  if minor == 0 then [] else renderHead code (relayable hs)

end LeanNginx
