import LeanNginxSpec.SECONDARY_SPECS.Responses
/-!
# Correctness: Responses

Primary specs: each is a plain-English statement followed by the `def … : Prop` that it
summarises. Each is the conjunction of secondary specs (`SECONDARY_SPECS/`), which state
the requirements of `SRC/LEAN/PROOFS/LeanNginx/Requirements.lean` in full, with the details.
The proofs are in `SRC/LEAN/PROOFS/LeanNginxProofs/Correctness/Responses.lean`, under the same names.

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
Every response says where its body ends: a Content-Length equal to the bytes that follow, or no
body at all for statuses that never have one (1xx, 204, 304). Errors the server makes itself are
4xx or 5xx codes unless a 'return' line sets another code, a HEAD request for a file gets the
headers a GET would get, and status lines, headers and error pages are written as the HTTP
grammar and nginx write them.
-/
def every_response_says_where_it_ends : Prop :=
  R19_response_framing ∧
  R26_rfc_musts ∧
  R40c_generated_heads ∧
  R51_nginx_compat

/--PRIMARY SPEC
Every 401 answer the server makes, also after internal redirects and as an error page, carries a
login prompt (WWW-Authenticate: Basic realm=…): 'nginx -t' refuses configurations that could
send a 401 without one, such as 'return 401'. This assumes the rate limits do not refuse with
401, which 'nginx -t' also rules out; a 401 relayed from another server is that server's own.
-/
def every_401_asks_for_a_password : Prop :=
  R72_no_bare_401

end LeanNginxSpec
