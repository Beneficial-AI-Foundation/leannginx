import LeanNginxSpec.SECONDARY_SPECS.RequestSmuggling
/-!
# Privacy & Security: Where one request ends and the next begins

Primary specs: each is a plain-English statement followed by the `def … : Prop` that it
summarises. Each is the conjunction of secondary specs (`SECONDARY_SPECS/`), which state
the requirements of `SRC/LEAN/PROOFS/LeanNginx/Requirements.lean` in full, with the details.
The proofs are in `SRC/LEAN/PROOFS/LeanNginxProofs/PrivacyAndSecurity/RequestSmuggling.lean`, under the same names.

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
Each request on a connection is read exactly as sent, and its body ends exactly where the HTTP
rules say (its Content-Length or its chunked encoding), so no request can be hidden inside
another one's body. Requests with conflicting or unclear framing, such as both Content-Length
and Transfer-Encoding or two different lengths, are refused and the connection is closed.
-/
def each_request_ends_exactly_where_its_framing_says : Prop :=
  R1_request_head ∧
  R30_framing ∧
  R34_chunked_requests ∧
  R42a_connection_loop

end LeanNginxSpec
