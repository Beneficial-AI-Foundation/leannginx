import LeanNginx.Access
/-!
# `limit_req` and `limit_conn` (nginx's `ngx_http_limit_req_module`, `ngx_http_limit_conn_module`), pure

A *zone* keeps one state per key; the only key is `$binary_remote_addr`, the client's address
(`ClientAddr`, the TCP peer, `clientOf`).

`limit_req` is nginx's leaky bucket (`ngx_http_limit_req_lookup`), in nginx's units: the rate is
kept in milli-requests per second (`rate=10r/s` is 10000, `rate=30r/m` is 500), the bucket level
`excess` in milli-requests, time in milliseconds. A request for a key whose state is
`(excess, last)` at time `now` makes the level `excess + 1000 - rate · (now - last) / 1000` (never
below 0); a key without a state starts at 0. The request is let through when that level is at most
`burst · 1000`, and only then is the state written (level, and `last := now`); a refused request
changes nothing. Without `nodelay`, a request let through with a level above `delay · 1000` is
delayed by `(level - delay · 1000) · 1000 / rate` ms, as in nginx (`limitDelayMs`).

`limit_conn` counts, per key, the requests being processed; a request is refused when the count is
already the limit, and the count goes down when the request is finished (`connAcquire`,
`connRelease`).

Memory is bounded: a zone is an array of `sets` lists of at most `zoneWays` states each
(`zoneSets`: a zone of `size` bytes holds `size / 64` request states or `size / 32` connection
states, as nginx's documentation counts). A key lives in the list its address hashes to
(`keySet`). A new key takes a free place in that list, or the place of a state that no longer
matters: a request state whose bucket has drained so far that the key behaves as a new one
(`reqStale`), a connection state whose count is 0 (removed at once). When there is no such place,
`limit_conn` refuses the request (as nginx, which answers `limit_conn_status` when its zone is
full), and `limit_req` evicts the list's least recently written state, as nginx evicts the least
recently used one (`ngx_http_limit_req_expire`). Unlike nginx, the evicted bucket is not
forgotten: the list keeps one *debt* state (`Table.floor`), the largest level an evicted state
would have now, which leaks like any other; a key without a state in that list starts from it
instead of from 0. So a new client is never refused for lack of room, while evicting a client's
state (by many other addresses sharing its list) never resets its bucket early, and the window
bound of R55 holds for every arrival sequence of every key.
-/
namespace LeanNginx

/-- `limit_req_zone $binary_remote_addr zone=name:size rate=…`. -/
structure ReqZone where
  name : Bytes
  /-- The number of lists (`zoneSets`); each holds at most `zoneWays` states. -/
  sets : Nat
  /-- Milli-requests per second (`10r/s` = 10000, `30r/m` = 500); at least 1. -/
  rate : Nat
  deriving Repr, DecidableEq, Inhabited

/-- `limit_conn_zone $binary_remote_addr zone=name:size`. -/
structure ConnZone where
  name : Bytes
  sets : Nat
  deriving Repr, DecidableEq, Inhabited

/-- `limit_req zone=name [burst=n] [nodelay | delay=n]`. -/
structure LimitReq where
  zone : Bytes
  /-- Requests over the rate let through at once (nginx's `burst`, default 0). -/
  burst : Nat := 0
  /-- `none` for `nodelay`; `some d`: requests over the first `d` excess ones are delayed
  (nginx's default is `delay=0`). -/
  delay : Option Nat := some 0
  deriving Repr, DecidableEq, Inhabited

/-- `limit_conn name n`. -/
structure LimitConn where
  zone : Bytes
  max : Nat
  deriving Repr, DecidableEq, Inhabited

/-- States per list. -/
def zoneWays : Nat := 8

/-- The number of lists of a zone of `size` bytes holding states of `stateBytes` bytes (at least
one list). -/
def zoneSets (size stateBytes : Nat) : Nat := max 1 (size / stateBytes / zoneWays)

/-- A number for a key: the address (0 for an unknown peer). -/
def keyNum : ClientAddr → Nat
  | .v4 a => 2 * a
  | .v6 a => 2 * a + 1
  | .unknown => 0

/-- The list a key lives in: its number mixed with the shell's random `seed`, modulo the number of
lists. Which list it is does not matter to the bounds (they hold for every choice); the mixing only
makes it hard for a client to pick addresses that share another client's list. (The constant is
the first factor: `Nat.mul` recurses on its second argument, so the kernel never unfolds the
constant when it meets `keySet` of an unknown key.) -/
def keySet (seed sets : Nat) (k : ClientAddr) : Nat :=
  (11400714819323198485 * (keyNum k + seed) % 18446744073709551616) % (max 1 sets)

/-! ## `limit_req` -/

/-- A key's request state: its bucket level (milli-requests) and the time of its last request let
through (ms). -/
structure ReqNode where
  excess : Nat
  last : Nat
  deriving Repr, DecidableEq, Inhabited

/-- What the bucket leaked in `ms` milliseconds at `rate`, in milli-requests (nginx:
`ctx->rate * ms / 1000`). -/
def leak (rate ms : Nat) : Nat := rate * ms / 1000

/-- nginx's level after one more request at `now` (`excess - rate·ms/1000 + 1000`, at least 0); a
key without a state starts at 0. -/
def reqLevel (rate now : Nat) : Option ReqNode → Nat
  | none => 0
  | some n => (n.excess + 1000) - leak rate (now - n.last)

/-- A state that has leaked so much that the key's next request would see level 0, as for a key
without a state: dropping it changes no decision. -/
def reqStale (rate now : Nat) (n : ReqNode) : Bool := n.excess + 1000 ≤ leak rate (now - n.last)

/-- The state after a request let through at `now` with level `e` (nginx keeps `last` when no
time has passed). -/
def reqNodeAfter (now e : Nat) : Option ReqNode → ReqNode
  | some n => { excess := e, last := if now - n.last = 0 then n.last else now }
  | none => { excess := e, last := now }

/-- One list of a zone: (key, state) pairs, newest first. -/
abbrev Bucket (α : Type) := List (ClientAddr × α)

/-- Put `(k, v)` in list `b`: replace `k`'s state, or take a free place, or the place of the first
key whose state `drop` says no longer matters. `none` when the list is full of states that matter. -/
def bucketPut {α : Type} (drop : α → Bool) (k : ClientAddr) (v : α) (b : Bucket α) : Option (Bucket α) :=
  if (b.lookup k).isSome then some ((k, v) :: b.filter (·.1 != k))
  else if b.length < zoneWays then some ((k, v) :: b)
  else match b.find? (fun e => (b.lookup e.1).any drop) with
    | some victim => some ((k, v) :: b.filter (fun e => e.1 != victim.1))
    | none => none

/-- A zone's lists, each with its debt (`none` until the list had to evict a state that still
mattered; only `limit_req` zones evict). -/
abbrev Table (α : Type) := Array (Bucket α × Option α)

/-- An empty zone of `sets` lists. -/
def Table.empty {α : Type} (sets : Nat) : Table α := Array.replicate (max 1 sets) ([], none)

/-- Key `k`'s list and its debt. -/
def Table.slot {α : Type} (t : Table α) (seed : Nat) (k : ClientAddr) : Bucket α × Option α :=
  (t[keySet seed t.size k]?).getD ([], none)

def Table.bucket {α : Type} (t : Table α) (seed : Nat) (k : ClientAddr) : Bucket α :=
  match t[keySet seed t.size k]? with
  | some p => p.1
  | none => []

/-- The debt of `k`'s list. -/
def Table.floor {α : Type} (t : Table α) (seed : Nat) (k : ClientAddr) : Option α :=
  match t[keySet seed t.size k]? with
  | some p => p.2
  | none => none

def Table.lookup {α : Type} (t : Table α) (seed : Nat) (k : ClientAddr) : Option α :=
  (t.bucket seed k).lookup k

/-- The state a request of `k` starts from: its own, else its list's debt. -/
def Table.eff {α : Type} (t : Table α) (seed : Nat) (k : ClientAddr) : Option α :=
  (t.lookup seed k).or (t.floor seed k)

/-- `put` `(k, v)` into `k`'s list (`bucketPut`); `none` when that list has no place. -/
def Table.put {α : Type} (t : Table α) (seed : Nat) (drop : α → Bool) (k : ClientAddr) (v : α) :
    Option (Table α) :=
  (bucketPut drop k v (t.bucket seed k)).map fun b =>
    t.setIfInBounds (keySet seed t.size k) (b, t.floor seed k)

/-- `put` `(k, v)`, and when `k`'s list has no place (full of states that matter), evict its least
recently written state (the last: every put places its key first), as nginx evicts the least
recently used node (`ngx_http_limit_req_expire`), folding it into the list's debt with `merge`. -/
def Table.putEvict {α : Type} (t : Table α) (seed : Nat) (drop : α → Bool) (merge : Option α → α → α)
    (k : ClientAddr) (v : α) : Table α :=
  match t.put seed drop k v with
  | some t' => t'
  | none =>
    t.setIfInBounds (keySet seed t.size k)
      ((k, v) :: (t.bucket seed k).dropLast,
        match (t.bucket seed k).getLast? with
        | some e => some (merge (t.floor seed k) e.2)
        | none => t.floor seed k)

/-- What is left of a state's level at `now` (milli-requests): `excess` minus the leak since
`last`. -/
def drained (rate now : Nat) (n : ReqNode) : Nat := n.excess - leak rate (now - n.last)

/-- A list's debt after evicting the state `n` at `now`: the larger of what is left of `n` and of
the old debt, as a state written at `now`. -/
def reqMerge (rate now : Nat) (fl : Option ReqNode) (n : ReqNode) : ReqNode :=
  { excess := max (drained rate now n) ((fl.map (drained rate now)).getD 0), last := now }

/-- The decision of one zone for a request of key `k` at `now` with `burst`: `some (level, table)`
when it is let through (the table with the new state), `none` when it is refused (the bucket is
full). The key's bucket is its state, else its list's debt (`Table.eff`); a list with no place
evicts (`Table.putEvict`), so a request is never refused for lack of room. -/
def reqTry (rate seed : Nat) (t : Table ReqNode) (k : ClientAddr) (now burst : Nat) :
    Option (Nat × Table ReqNode) :=
  let old := t.eff seed k
  let e := reqLevel rate now old
  if e ≤ burst * 1000 then
    some (e, t.putEvict seed (reqStale rate now) (reqMerge rate now) k (reqNodeAfter now e old))
  else none

/-- The delay nginx imposes on a request let through with level `e` (ms): none with `nodelay`,
else `(e - d·1000) · 1000 / rate` above `delay=d`. -/
def limitDelayMs (rate e : Nat) (delay : Option Nat) : Nat :=
  match delay with
  | none => 0
  | some d => if e ≤ d * 1000 then 0 else (e - d * 1000) * 1000 / max 1 rate

/-! ## `limit_conn` -/

/-- Acquire one place for key `k` with limit `max`: `some table` (count + 1) when the count is
below `max` and the list has a place, else `none` (refused). States with count 0 are never kept. -/
def connAcquire (seed : Nat) (t : Table Nat) (k : ClientAddr) (max : Nat) : Option (Table Nat) :=
  let c := (t.lookup seed k).getD 0
  if c < max then t.put seed (· == 0) k (c + 1) else none

/-- Release one place of key `k` (the request is finished): count − 1, and the state is removed at
0. -/
def connRelease (seed : Nat) (t : Table Nat) (k : ClientAddr) : Table Nat :=
  let b := t.bucket seed k
  let c := (b.lookup k).getD 0
  let b' := if c ≤ 1 then b.filter (·.1 != k) else (k, c - 1) :: b.filter (·.1 != k)
  t.setIfInBounds (keySet seed t.size k) (b', t.floor seed k)

/-! ## The limiter: every zone, and one request's decision -/

/-- The limiter's state: each `limit_req_zone`'s and `limit_conn_zone`'s table, in configuration
order, and the hashing seed. -/
structure Limiter where
  seed : Nat
  reqs : List (Table ReqNode)
  conns : List (Table Nat)
  deriving Inhabited

/-- A fresh limiter for these zones. -/
def Limiter.init (seed : Nat) (rz : List ReqZone) (cz : List ConnZone) : Limiter :=
  { seed, reqs := rz.map fun z => Table.empty z.sets, conns := cz.map fun z => Table.empty z.sets }

/-- The limits that apply at a hop: the location's `limit_req` and `limit_conn` lists, each with
its status. -/
structure LimitAsk where
  reqs : List LimitReq := []
  reqStatus : Nat := 503
  conns : List LimitConn := []
  connStatus : Nat := 503
  deriving Repr, DecidableEq, Inhabited

/-- What the limiter decided for a request (`Vars.reqGate`, `Vars.connGate`). -/
inductive Gate where
  /-- Not decided yet: a hop with limits stops and asks (`Final.limit`). -/
  | pending
  /-- Let through (or no limit applied). -/
  | passed
  /-- Refused: the hop answers this status. -/
  | refused (code : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- Every element, when none is `none`. -/
def optAll {α : Type} : List (Option α) → Option (List α)
  | [] => some []
  | none :: _ => none
  | some a :: r => (optAll r).map (a :: ·)

/-- The `limit_req` line of the list for zone `z` (the first naming it; `nginx -t` refuses a
second one, as nginx does). -/
def reqAskOf (reqs : List LimitReq) (z : ReqZone) : Option LimitReq := reqs.find? (·.zone == z.name)

/-- One zone's part of a request's `limit_req` check: an unasked zone is unchanged; an asked one
gives `reqTry`'s table and the delay, or `none` (refused). -/
def reqZoneTry (seed : Nat) (k : ClientAddr) (now : Nat) (reqs : List LimitReq) (z : ReqZone)
    (t : Table ReqNode) : Option (Table ReqNode × Nat) :=
  match reqAskOf reqs z with
  | none => some (t, 0)
  | some r => (reqTry z.rate seed t k now r.burst).map fun (e, t') => (t', limitDelayMs z.rate e r.delay)

/-- Check every zone for the `limit_req` list `reqs`, key `k`, time `now`: when every asked zone
lets the request through, the zones' new tables and the largest delay; else `none`, and no zone
changes (nginx accounts a request in its zones only when all of them let it through). A line
naming no zone refuses (`nginx -t` refuses it first). -/
def reqAll (rz : List ReqZone) (lim : Limiter) (k : ClientAddr) (now : Nat) (reqs : List LimitReq) :
    Option (Limiter × Nat) :=
  if reqs.all (fun r => rz.any (·.name == r.zone)) then
    match optAll ((rz.zip lim.reqs).map fun (z, t) => reqZoneTry lim.seed k now reqs z t) with
    | some res => some ({ lim with reqs := res.map (·.1) }, res.foldl (fun d x => Nat.max d x.2) 0)
    | none => none
  else none

/-- The `limit_conn` line of the list for zone `z` (the first naming it). -/
def connAskOf (conns : List LimitConn) (z : ConnZone) : Option LimitConn := conns.find? (·.zone == z.name)

/-- One zone's part of a request's `limit_conn` check. -/
def connZoneTry (seed : Nat) (k : ClientAddr) (conns : List LimitConn) (z : ConnZone) (t : Table Nat) :
    Option (Table Nat) :=
  match connAskOf conns z with
  | none => some t
  | some c => connAcquire seed t k c.max

/-- Acquire a place in every zone of the `limit_conn` list; all or none. -/
def connAll (cz : List ConnZone) (lim : Limiter) (k : ClientAddr) (conns : List LimitConn) : Option Limiter :=
  if conns.all (fun c => cz.any (·.name == c.zone)) then
    (optAll ((cz.zip lim.conns).map fun (z, t) => connZoneTry lim.seed k conns z t)).map
      fun ts => { lim with conns := ts }
  else none

/-- Release the places a request holds (its `limit_conn` list, once it is finished). -/
def connFree (cz : List ConnZone) (lim : Limiter) (k : ClientAddr) (conns : List LimitConn) : Limiter :=
  { lim with conns := (cz.zip lim.conns).map fun (z, t) =>
      if (connAskOf conns z).isSome then connRelease lim.seed t k else t }

/-- Whether a hop with limits `ask` must ask the limiter, given the gates decided so far: a
`limit_req` list with an undecided gate, or a `limit_conn` list with one. nginx applies each module
once per request (`r->main->limit_req_status`, `limit_conn_status`), at the first location of the
request that has its directives. -/
def limitAsks (ask : LimitAsk) (rg cg : Gate) : Bool :=
  (rg == .pending && !ask.reqs.isEmpty) || (cg == .pending && !ask.conns.isEmpty)

/-- The limiter's answer to a hop's question `ask` for key `k` at `now`, given the gates decided so
far: `limit_req` first (when its list is not empty and its gate undecided: all its zones let the
request through, or it is refused with `reqStatus`, and a refused request changes no zone), then,
if the request was not refused, `limit_conn` (likewise: a place in every zone, or refused with
`connStatus`). A gate that is decided, or whose list is empty, is left as it is. The result: the
new limiter, the two gates, the delay in ms, and the `limit_conn` list now held (to release when
the request is finished). -/
def limitDecide (rz : List ReqZone) (cz : List ConnZone) (lim : Limiter) (k : ClientAddr)
    (now : Nat) (ask : LimitAsk) (rg cg : Gate) : Limiter × Gate × Gate × Nat × List LimitConn :=
  if rg == .pending && !ask.reqs.isEmpty then
    match reqAll rz lim k now ask.reqs with
    | some (l, d) => connStage cz k ask cg l .passed d
    | none => (lim, .refused ask.reqStatus, cg, 0, [])
  else connStage cz k ask cg lim rg 0
where
  /-- The `limit_conn` part, after `limit_req` let the request through (or did not apply). -/
  connStage (cz : List ConnZone) (k : ClientAddr) (ask : LimitAsk) (cg : Gate) (l : Limiter) (rg' : Gate)
      (d : Nat) : Limiter × Gate × Gate × Nat × List LimitConn :=
    if cg == .pending && !ask.conns.isEmpty then
      match connAll cz l k ask.conns with
      | some l' => (l', rg', .passed, d, ask.conns)
      | none => (l, rg', .refused ask.connStatus, d, [])
    else (l, rg', cg, d, [])

/-! ## A request's gates across its hops

nginx applies `limit_req` and `limit_conn` once per request (`r->main->limit_req_status`,
`limit_conn_status`), at the first hop (location, after internal redirects) that has them. The
answer is computed by re-running the request's hops with what the limiter decided so far
(`Vars.gates`): a hop whose limits are undecided stops with `Final.limit` (the shell asks the
limiter, `limitDecide`, and runs the request again); the hop that asked answers a refusal with its
status; every other hop goes on as without limits. -/

/-- The two gates of a request and the hop (`serveLoop`'s remaining hops, which is different at
every hop of a run) whose question decided each. -/
structure Gates where
  req : Gate := .pending
  reqAt : Nat := 0
  conn : Gate := .pending
  connAt : Nat := 0
  deriving Repr, DecidableEq, Inhabited

/-- What a hop does about limits. -/
inductive GateAt where
  /-- Ask the limiter (`Final.limit`). -/
  | ask
  /-- Answer this status (the hop's limit refused the request). -/
  | refuse (code : Nat)
  /-- Go on. -/
  | go
  deriving Repr, DecidableEq, Inhabited

def Gate.code : Gate → Option Nat
  | .refused c => some c
  | _ => none

/-- The status a refusal decided at hop `n` answers (`limit_req` first). -/
def Gates.refusedAt (g : Gates) (n : Nat) : Option Nat :=
  (if g.reqAt == n then g.req.code else none) <|> (if g.connAt == n then g.conn.code else none)

/-- What hop `n`, whose location has limits `ask`, does. -/
def gateAt (g : Gates) (ask : LimitAsk) (n : Nat) : GateAt :=
  match g.refusedAt n with
  | some c => .refuse c
  | none => if limitAsks ask g.req g.conn then .ask else .go

/-- The gates after the limiter answered hop `n` with `rg`, `cg`. -/
def Gates.after (g : Gates) (n : Nat) (rg cg : Gate) : Gates :=
  { req := rg, reqAt := if g.req == .pending && rg != .pending then n else g.reqAt,
    conn := cg, connAt := if g.conn == .pending && cg != .pending then n else g.connAt }

/-! ## The shell's calls to the limiter

The shell keeps one limiter per worker process, shared by its connections: the zones and the
latest clock reading the limiter used (`LimState`). Each call (`LimCall`) is applied with
`limTrans` as one atomic step (`Main.ioOps` holds a mutex around it), so the calls of all
connections form one sequence. The clock the limiter uses is `max now last`: it never goes back,
whatever the clock reading the shell passed. -/

/-- A call to the limiter: a hop's question (`limitDecide` at the shell's clock reading `now`), or
giving back the `limit_conn` places a finished request held (`connFree`). -/
inductive LimCall where
  | ask (k : ClientAddr) (now : Nat) (ask : LimitAsk) (rg cg : Gate)
  | free (k : ClientAddr) (held : List LimitConn)
  deriving Repr, Inhabited

/-- The limiter's answer to an `ask`: the two gates, the delay in ms, and the `limit_conn` list
now held (to give back when the request is finished). A `free` gets the default. -/
structure LimReply where
  rg : Gate := .pending
  cg : Gate := .pending
  delay : Nat := 0
  took : List LimitConn := []
  deriving Repr, Inhabited

/-- The limiter's state: its zones and the latest clock reading it used. -/
abbrev LimState := Limiter × Nat

/-- One call, applied atomically to the limiter's state. An `ask` uses the clock `max now last`
(so the limiter's times never decrease) and keeps that time as the new `last`. -/
def limTrans (rz : List ReqZone) (cz : List ConnZone) : LimCall → LimState → LimReply × LimState
  | .ask k now a rg cg, (lim, last) =>
    let t := max now last
    let r := limitDecide rz cz lim k t a rg cg
    ({ rg := r.2.1, cg := r.2.2.1, delay := r.2.2.2.1, took := r.2.2.2.2 }, (r.1, t))
  | .free k held, (lim, last) => ({}, (connFree cz lim k held, last))

end LeanNginx
