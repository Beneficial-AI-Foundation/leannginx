import LeanNginxSpec.SECONDARY_SPECS.Redirects
/-!
# Privacy & Security: Where redirects can send a visitor

Primary specs: each is a plain-English statement followed by the `def … : Prop` that it
summarises. Each is the conjunction of secondary specs (`SECONDARY_SPECS/`), which state
the requirements of `SRC/LEAN/PROOFS/LeanNginx/Requirements.lean` in full, with the details.
The proofs are in `SRC/LEAN/PROOFS/LeanNginxProofs/PrivacyAndSecurity/Redirects.lean`, under the same names.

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
Every redirect the server makes comes from its configuration or adds the missing slash to a
folder's address. A redirect leaves this site only when the configuration writes a full address,
and then goes to the host written there (or to the request's own Host where the configuration
uses $host); a redirect to a path starts with exactly one '/', or is a relative path (no scheme,
no leading '/' or '\'), so a browser can never read it as another site. This covers redirects the server makes itself, not those passed on from another
server or written with add_header.
-/
def redirects_stay_on_this_site_unless_configured : Prop :=
  R25_server_name_from_config ∧
  R33_redirects

end LeanNginxSpec
