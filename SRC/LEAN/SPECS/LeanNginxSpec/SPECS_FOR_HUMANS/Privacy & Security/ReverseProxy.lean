import LeanNginxSpec.SECONDARY_SPECS.ReverseProxy
/-!
# Privacy & Security: Requests passed on to another server

Primary specs: each is a plain-English statement followed by the `def … : Prop` that it
summarises. Each is the conjunction of secondary specs (`SECONDARY_SPECS/`), which state
the requirements of `SRC/LEAN/PROOFS/LeanNginx/Requirements.lean` in full, with the details.
The proofs are in `SRC/LEAN/PROOFS/LeanNginxProofs/PrivacyAndSecurity/ReverseProxy.lean`, under the same names.

Assumptions (the same for every spec; see "Assumptions" in `README.md` and "Outside this
contract" in `SRC/LEAN/PROOFS/LeanNginx/Requirements.lean`): the proofs are about the server's Lean
code. The operating system's network, file and clock calls are assumed to do what the server's
model of them says, and LeanTLS's socket code what LeanTLS's model says. Trusted as well: the Lean
kernel, the Lean and C compilers, the Lean runtime and libuv, the C in `SRC/NATIVE/reuseport.c`,
LeanTLS (its own proofs and trusted base) and lean-zip (whose C primitives the server runs). Where
a spec rests on more than this, its text says so.
-/

namespace LeanNginxSpec

/--PRIMARY SPEC
When a request is passed to another server with proxy_pass, that server gets the path that was
checked here, re-encoded so that it cannot be read as a different path ('..' in any spelling,
backslashes, line breaks or spaces); when proxy_pass has a path, the request cannot climb out of
it. A forwarded address is never longer than this server itself accepts (8192 bytes): a longer
one is refused with error 414.
-/
def forwarded_paths_cannot_be_bent : Prop :=
  R17_proxy_target ∧
  R53_proxy_uri_confined ∧
  R74_proxy_target_len

/--PRIMARY SPEC
A request passed to another server carries exactly one Host (the host proxy_pass names, or a
valid value set with proxy_set_header), exactly one correct Content-Length when it has a body,
no connection-specific header of the client's, none it names in Connection (the proxy sends its
own Connection: close) and one line per header. proxy_set_header removes or replaces
exactly the headers it names, so 'proxy_set_header Authorization ""' keeps the client's password
from the other server. The other server's answer is passed back only if its length is
unambiguous; otherwise the client gets error 502.
-/
def forwarded_headers_are_unambiguous : Prop :=
  R31_proxy_heads ∧
  R36_proxy_set_header ∧
  R75_upstream_host

end LeanNginxSpec
