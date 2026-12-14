import LeanNginx.Bytes
import LeanNginx.Http
import LeanNginx.Serve
/-!
# Vocabulary of `LeanNginx.Proofs.Frame`

Definitions the requirements and specs are stated in, moved unchanged from
`SRC/LEAN/PROOFS/LeanNginx/Proofs/Frame.lean` (which imports this module and proves
their properties). Definitions only: SPECS imports CODE and nothing from PROOFS.
-/

namespace LeanNginx.Proofs
set_option linter.unusedSimpArgs false

/-- No head ends at or after the first non-empty-line byte and before `k`. -/
def NoEndBefore (b : ByteArray) (k : Nat) : Prop :=
  ∀ j, skipNL b 0 ≤ j → j < k → headEndAt b j = none

end LeanNginx.Proofs
