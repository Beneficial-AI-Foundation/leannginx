import LeanNginx.Bytes
import LeanNginx.Config
import LeanNginx.Route
import LeanNginx.Uri
/-!
# Vocabulary of `LeanNginx.Proofs.Serve`

Definitions the requirements and specs are stated in, moved unchanged from
`SRC/LEAN/PROOFS/LeanNginx/Proofs/Serve.lean` (which imports this module and proves
their properties). Definitions only: SPECS imports CODE and nothing from PROOFS.
-/

namespace LeanNginx.Proofs
set_option linter.unusedSimpArgs false

/-- `p` is the file the path `np` names in location `l`. -/
def FileOf (l : Location) (eff : Settings) (np : NPath) (p : Bytes) : Prop :=
  ∃ base segs, fsTarget l eff np = some (base, segs) ∧ p = base ++ joinSegs segs

end LeanNginx.Proofs
