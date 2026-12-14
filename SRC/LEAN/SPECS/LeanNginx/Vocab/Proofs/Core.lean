import LeanNginx.Bytes
import LeanNginx.Route
/-!
# Vocabulary of `LeanNginx.Proofs.Core`

Definitions the requirements and specs are stated in, moved unchanged from
`SRC/LEAN/PROOFS/LeanNginx/Proofs/Core.lean` (which imports this module and proves
their properties). Definitions only: SPECS imports CODE and nothing from PROOFS.
-/

namespace LeanNginx.Proofs
set_option linter.unusedSimpArgs false
open LeanNginx

/-- Does `stat` report a regular file? -/
def statFile : Option Kind → Bool
  | some (.file _ _) => true
  | _ => false

/-- Does `stat` report a directory? -/
def statDir : Option Kind → Bool
  | some .dir => true
  | _ => false

end LeanNginx.Proofs
