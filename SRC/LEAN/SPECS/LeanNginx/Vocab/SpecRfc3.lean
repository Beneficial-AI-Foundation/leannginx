import LeanNginx.Bytes
import LeanNginx.Config
import LeanNginx.ShellModel
/-!
# Vocabulary of `LeanNginx.SpecRfc3`

Definitions the requirements and specs are stated in, moved unchanged from
`SRC/LEAN/PROOFS/LeanNginx/SpecRfc3.lean` (which imports this module and proves
their properties). Definitions only: SPECS imports CODE and nothing from PROOFS.
-/

namespace LeanNginx.Spec
open LeanNginx LeanNginx.Shell LeanNginx.Model

/-- The `close_notify` alert's body: level warning (1), description `close_notify` (0). -/
def closeNotify : Bytes := [1, 0]

/-- The TLS record (content type and content) an event of the TLS channel asks for: a write of
data is application data (23), a close is the `close_notify` alert (21); an empty write is no
record. -/
def tlsRec : Ev → List (UInt8 × Bytes)
  | .send .tls b => if b.data.toList = [] then [] else [(23, b.data.toList)]
  | .close .tls => [(21, closeNotify)]
  | _ => []

/-- The records a trace asks the TLS link for, in order. -/
def tlsPlan (es : List Ev) : List (UInt8 × Bytes) := es.flatMap tlsRec

end LeanNginx.Spec
