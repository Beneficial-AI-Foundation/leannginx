import LeanNginx.Access
import LeanNginx.Bytes
import LeanNginx.Limit
import LeanNginx.ShellModel
import LeanNginx.Vocab.Proofs.Limit
/-!
# Vocabulary of `LeanNginx.SpecShellLimit`

Definitions the requirements and specs are stated in, moved unchanged from
`SRC/LEAN/PROOFS/LeanNginx/SpecShellLimit.lean` (which imports this module and proves
their properties). Definitions only: SPECS imports CODE and nothing from PROOFS.
-/

namespace LeanNginx.Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
open LeanNginx LeanNginx.Shell LeanNginx.Model LeanNginx.Proofs
variable (S : Snap)

/-- The wait for a delay of `d` ms: one `sleep d`, none when `d` is 0. -/
def pauseLog (d : Nat) : List LimIO := if d > 0 then [.sleep d] else []

/-- Giving back the places `held` of client `k`: nothing when there are none, else exactly one
`free` of exactly those places. -/
def FreeLog (k : ClientAddr) (held : List LimitConn) (F : List LimIO) : Prop :=
  (held.isEmpty = true ∧ F = []) ∨ (held.isEmpty = false ∧ ∃ r, F = [.call (.free k held) r])

/-- **The limiter calls and waits of one request of client `k`**: nothing; or a question (`ask`,
with a clock reading, the limits of the hop and the gates decided so far) with the reply `r` it
got, then a wait of exactly `r.delay` ms when that is not 0, then the records of the rest of the
request (again of this form), then — when the reply took `limit_conn` places — exactly one `free`
of exactly those places for the same client. -/
inductive LimLog (k : ClientAddr) : List LimIO → Prop
  | none : LimLog k []
  | ask (now : Nat) (a : LimitAsk) (rg cg : Gate) (r : LimReply) (rest F : List LimIO) :
      LimLog k rest → FreeLog k r.took F →
      LimLog k (.call (.ask k now a rg cg) r :: (pauseLog r.delay ++ rest ++ F))

/-- The `LimEvent` a call is, at the limiter's time (`max now last` for an `ask`, `last` for a
`free`). -/
def limEventOf (c : LimCall) (last : Nat) : LimEvent :=
  match c with
  | .ask k now a rg cg => .ask k (max now last) a rg cg
  | .free k held => .free k last held

/-- Apply a sequence of calls from a state: the final state and the events, in order. -/
def limTransRun (rz : List ReqZone) (cz : List ConnZone) : LimState → List LimCall → LimState × List LimEvent
  | s, [] => (s, [])
  | s, c :: cs =>
    let r := limTransRun rz cz (limTrans rz cz c s).2 cs
    (r.1, limEventOf c s.2 :: r.2)

end LeanNginx.Spec
