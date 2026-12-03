import PROOF.LeanNginxProofs.AccessControl
import PROOF.LeanNginxProofs.PathTraversal
import PROOF.LeanNginxProofs.RequestSmuggling
import PROOF.LeanNginxProofs.HeaderInjection
import PROOF.LeanNginxProofs.ReverseProxy
import PROOF.LeanNginxProofs.OpenRedirects
import PROOF.LeanNginxProofs.ListingPages
import PROOF.LeanNginxProofs.RefusedDirectives
import PROOF.LeanNginxProofs.ErrorAnswersAndLogs
import PROOF.LeanNginxProofs.Disclosure
import PROOF.LeanNginxProofs.Bounds
import PROOF.LeanNginxProofs.Locations
import PROOF.LeanNginxProofs.ServingFiles
import PROOF.LeanNginxProofs.VirtualHosts
import PROOF.LeanNginxProofs.Responses
import PROOF.LeanNginxProofs.Configuration

/-!
# leannginx: the proofs (PROOF)

`PROOF/LeanNginxProofs/<Group>.lean`: one theorem per requirement, with the spec's name and typed
by it (`theorem R7_no_traversal : LeanNginxSpec.R7_no_traversal`).

Everything else here exists only to prove them: the lemmas (`PROOF.LeanNginx.Proofs.*`), the
specification suites with their conformance vectors (`PROOF.LeanNginx.Spec*`, namespace
`LeanNginx.Spec`), Drepper's SHA-256-crypt vector (`PROOF.LeanNginx.Proofs.CryptVector.*`) and the
generated axiom audit (`PROOF.LeanNginx.Audit`, built with the library but not imported here).
-/
