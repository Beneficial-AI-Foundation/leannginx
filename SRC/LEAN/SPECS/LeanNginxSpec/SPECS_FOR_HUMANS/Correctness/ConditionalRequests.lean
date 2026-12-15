import LeanNginxSpec.SECONDARY_SPECS.ConditionalRequests
/-!
# Correctness: Caching and conditional requests

Primary specs: each is a plain-English statement followed by the `def … : Prop` that it
summarises. Each is the conjunction of secondary specs (`SECONDARY_SPECS/`), which state
the requirements of `SRC/LEAN/PROOFS/LeanNginx/Requirements.lean` in full, with the details.
The proofs are in `SRC/LEAN/PROOFS/LeanNginxProofs/Correctness/ConditionalRequests.lean`, under the same names.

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
For files, the conditional headers (If-Match, If-Unmodified-Since, If-None-Match, If-Modified-
Since, If-Range) are evaluated exactly in the order RFC 9110 gives, so '304 Not Modified' is
sent only when the client's copy matches: its entity tag (equal size and modification second;
times before 1970 count as 1970) or, without If-None-Match, a date not earlier than the file's
modification time. A file that changed but kept its size and second, or whose new modification
time is not later than the client's date, therefore also gets 304. Dates are written in the standard HTTP format and read
in all three, and a file changed in the current second gets only a weak tag. Answers relayed
from another server are passed on without evaluating these headers.
-/
def conditional_requests_follow_rfc_9110 : Prop :=
  R21_not_modified ∧
  R37_preconditions ∧
  R47_rfc_musts ∧
  R49_dates_and_tags ∧
  R71_rfc_round3

end LeanNginxSpec
