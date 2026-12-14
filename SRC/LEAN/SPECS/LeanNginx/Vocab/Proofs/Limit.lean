import LeanNginx.Access
import LeanNginx.Bytes
import LeanNginx.Limit
/-!
# Vocabulary of `LeanNginx.Proofs.Limit`

Definitions the requirements and specs are stated in, moved unchanged from
`SRC/LEAN/PROOFS/LeanNginx/Proofs/Limit.lean` (which imports this module and proves
their properties). Definitions only: SPECS imports CODE and nothing from PROOFS.
-/

namespace LeanNginx.Proofs
open LeanNginx
attribute [local irreducible] keySet

/-- Every list of a table keeps at most `zoneWays` states (and its one debt). -/
def Table.Bounded {α : Type} (t : Table α) : Prop := ∀ x ∈ t, x.1.length ≤ zoneWays

end LeanNginx.Proofs

namespace LeanNginx.Proofs

/-- The count of key `k` in a `limit_conn` table (0 without a state). -/
def connCount (seed : Nat) (t : Table Nat) (k : ClientAddr) : Nat := (t.lookup seed k).getD 0

end LeanNginx.Proofs

namespace LeanNginx

inductive LimEvent where
  | ask (key : ClientAddr) (now : Nat) (ask : LimitAsk) (rg cg : Gate)
  | free (key : ClientAddr) (now : Nat) (held : List LimitConn)
  deriving Repr, Inhabited

def LimEvent.time : LimEvent → Nat
  | .ask _ now _ _ _ => now
  | .free _ now _ => now

/-- One call: the new limiter, and for an `ask` the gates and the held list. -/
def limStep (rz : List ReqZone) (cz : List ConnZone) (lim : Limiter) : LimEvent → Limiter × Option (Gate × Gate × List LimitConn)
  | .ask k now a rg cg =>
    let r := limitDecide rz cz lim k now a rg cg
    (r.1, some (r.2.1, r.2.2.1, r.2.2.2.2))
  | .free k _ held => (connFree cz lim k held, none)

/-- The limiter after a sequence of calls. -/
def limAfter (rz : List ReqZone) (cz : List ConnZone) (lim : Limiter) : List LimEvent → Limiter
  | [] => lim
  | e :: es => limAfter rz cz (limStep rz cz lim e).1 es

/-- Whether an `ask` call applies `limit_req` zone `z`: its gate was undecided and its list names
`z`. -/
def asksReq (z : ReqZone) : LimEvent → Bool
  | .ask _ _ a rg _ => rg == .pending && (reqAskOf a.reqs z).isSome
  | .free .. => false

/-- The requests of key `k` let through by `limit_req` at a time in `[t0, t1]` among those that
applied zone `z`: the calls whose `limit_req` gate went from undecided to passed. -/
def reqPassed (rz : List ReqZone) (cz : List ConnZone) (z : ReqZone) (k : ClientAddr) (t0 t1 : Nat) :
    Limiter → List LimEvent → Nat
  | _, [] => 0
  | lim, e :: es =>
    (match e, (limStep rz cz lim e).2 with
     | .ask k' now _ _ _, some (rg', _, _) =>
       if asksReq z e && k' == k && decide (t0 ≤ now) && decide (now ≤ t1) && rg' == .passed then 1 else 0
     | _, _ => 0) + reqPassed rz cz z k t0 t1 (limStep rz cz lim e).1 es

/-- The number of requests of key `k` holding a place in `limit_conn` zone `z` after a sequence of
calls, starting from `n`: one more for each `ask` of `k` whose `limit_conn` gate went from
undecided to passed with `z` in its list, one fewer for each `free` of `k` whose held list has
`z` (the shell frees exactly the list an `ask` returned, once the request is finished). -/
def connHeld (rz : List ReqZone) (cz : List ConnZone) (z : ConnZone) (k : ClientAddr) :
    Limiter → List LimEvent → Nat → Nat
  | _, [], n => n
  | lim, .ask k' now a rg cg :: es, n =>
    let r := limitDecide rz cz lim k' now a rg cg
    connHeld rz cz z k r.1 es
      (if k' == k && cg == .pending && (connAskOf a.conns z).isSome && r.2.2.1 == .passed then n + 1 else n)
  | lim, .free k' _ held :: es, n =>
    connHeld rz cz z k (connFree cz lim k' held) es (if k' == k && (connAskOf held z).isSome then n - 1 else n)

end LeanNginx

namespace LeanNginx.Proofs

/-- Every zone of the limiter has its configured number of lists, each of at most `zoneWays`
states. -/
def ZonesOk (rz : List ReqZone) (cz : List ConnZone) (lim : Limiter) : Prop :=
  lim.reqs.length = rz.length ∧ lim.conns.length = cz.length ∧
  (∀ (j : Nat) (z : ReqZone) (t : Table ReqNode), rz[j]? = some z → lim.reqs[j]? = some t →
    t.size = max 1 z.sets ∧ Table.Bounded t) ∧
  (∀ (j : Nat) (z : ConnZone) (t : Table Nat), cz[j]? = some z → lim.conns[j]? = some t →
    t.size = max 1 z.sets ∧ Table.Bounded t)

end LeanNginx.Proofs
