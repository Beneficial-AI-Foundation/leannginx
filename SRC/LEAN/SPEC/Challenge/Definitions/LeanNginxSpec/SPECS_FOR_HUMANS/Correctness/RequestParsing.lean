import LeanNginxSpec.SECONDARY_SPECS.RequestParsing
/-!
# Correctness: Reading requests

Primary specs: each is a plain-English statement followed by the `def … : Prop` that it
summarises. Each is the conjunction of secondary specs (`SECONDARY_SPECS/`), which state
the requirements of `SRC/LEAN/PROOFS/LeanNginx/Requirements.lean` in full, with the details.
The proofs are in `SRC/LEAN/PROOFS/LeanNginxProofs/Correctness/RequestParsing.lean`, under the same names.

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
Only the request forms HTTP/1.1 allows are accepted: a path starting with '/', or a full http://
or https:// address that names a host. Header values are read without surrounding spaces and
list headers element by element, request heads over 32 KiB are refused (414 or 431), and headers
the server does not act on change nothing in its answer unless the configuration reads them.
-/
def requests_are_read_as_http_1_1_says : Prop :=
  R40a_request_targets ∧
  R40b_received_fields ∧
  R61_ignored_fields

end LeanNginxSpec
