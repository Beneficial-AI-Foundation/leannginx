import LeanNginxSpec.SECONDARY_SPECS.HeaderInjection
/-!
# Privacy & Security: Header lines and log lines

Primary specs: each is a plain-English statement followed by the `def … : Prop` that it
summarises. Each is the conjunction of secondary specs (`SECONDARY_SPECS/`), which state
the requirements of `SRC/LEAN/PROOFS/LeanNginx/Requirements.lean` in full, with the details.
The proofs are in `SRC/LEAN/PROOFS/LeanNginxProofs/PrivacyAndSecurity/HeaderInjection.lean`, under the same names.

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
Nothing a client sends, no file name and no configuration text can add a header line or end a
header block early: header values the server reads contain no line breaks, and every header
block it writes, to clients and to other servers, has exactly one line per header, each
following the HTTP grammar.
-/
def nothing_can_add_lines_to_a_header : Prop :=
  R2_request_values_inert ∧
  R18_no_response_splitting ∧
  R70_field_grammar

/--PRIMARY SPEC
When error_page replaces an error's page, the answer keeps the headers that error needs: the
login prompt of a 401 from a password check and the list of allowed methods of a 405. Every
request byte written to the access log is escaped to printable text, so a request always makes
exactly one log line and cannot forge others.
-/
def error_pages_keep_their_headers_and_log_lines_cannot_be_forged : Prop :=
  R32_errors_and_logs

end LeanNginxSpec
