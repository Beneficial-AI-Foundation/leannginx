import LeanNginx.Access
import LeanNginx.Auth
import LeanNginx.Bytes
import LeanNginx.Chunked
import LeanNginx.Config
import LeanNginx.Crypt
import LeanNginx.Http
import LeanNginx.Limit
import LeanNginx.Multipart
import LeanNginx.Prefix
import LeanNginx.Proxy
import LeanNginx.ProxyManners
import LeanNginx.Regex
import LeanNginx.RegexCap
import LeanNginx.Response
import LeanNginx.Route
import LeanNginx.Serve
import LeanNginx.Shell
import LeanNginx.TlsLink
import LeanNginx.Uri
/-!
# LeanNginx (CODE)

The implementation: the pure, specified layer and the shell that the `lnginx` executable runs
(`Main.lean`). Nothing here imports SPECS or PROOFS (checked by `SRC/TOOLS/check_layers.py`).
What is promised about it is in `SRC/LEAN/SPECS` (library `LeanNginxSpec`), the proofs are in
`SRC/LEAN/PROOFS` (library `LeanNginxProofs`).
-/
