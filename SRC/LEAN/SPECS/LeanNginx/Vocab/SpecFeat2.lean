import LeanNginx.Bytes
import LeanNginx.Config
/-!
# Vocabulary of `LeanNginx.SpecFeat2`

Definitions the requirements and specs are stated in, moved unchanged from
`SRC/LEAN/PROOFS/LeanNginx/SpecFeat2.lean` (which imports this module and proves
their properties). Definitions only: SPECS imports CODE and nothing from PROOFS.
-/

namespace LeanNginx.Spec
open LeanNginx

/-- What leannginx does not implement and `nginx -t` refuses wherever it stands: a `server_name`
argument starting with `~` (a regex name) and an `error_page` code written `=code`. -/
def Unsupported (c : Directive) : Prop :=
  (c.name = b!"server_name" ∧ ∃ a ∈ c.args, a.head? = some 126) ∨
  (c.name = b!"error_page" ∧ ∃ a ∈ c.args.dropLast, a.head? = some 61)

end LeanNginx.Spec
