import CODE.LeanNginx.Bytes
import CODE.LeanNginx.Uri
import CODE.LeanNginx.Http
import CODE.LeanNginx.Regex
import CODE.LeanNginx.Config
import CODE.LeanNginx.Route
import CODE.LeanNginx.Response
import CODE.LeanNginx.Auth
import CODE.LeanNginx.Crypt
import CODE.LeanNginx.Serve
import CODE.LeanNginx.Proxy

/-!
# leannginx: the implementation (CODE)

The pure, specified layer of the server, on `Bytes := List UInt8`. The IO shell is `CODE.Main`
(the `lnginx` executable); it asks these functions for every decision. The requirements they
satisfy are stated in `SPEC.LeanNginxSpec` and proved in `PROOF.LeanNginxProofs`.
-/
