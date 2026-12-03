import SPEC.LeanNginxSpec.Vocabulary

/-!
# Security: Header injection

Header injection: bytes from a client, a file name or the configuration cannot add a header line or
end a header block early.
-/

set_option linter.unusedVariables false

namespace LeanNginxSpec
open LeanNginx LeanNginx.Proofs

/--PRIMARY SPEC
Nothing a client sends in a request can start a new line: header values contain no line breaks or
zero bytes; the host name also contains no spaces, slashes, double quotes or '<'; and the query
string contains no control characters or spaces.

**R2. What a client sends cannot start a new line anywhere.** Header values carry no NUL,
CR or LF; the host carries none of NUL, CR, LF, space, `/`, `"`, `<`; the query is made of
request-target bytes. So a value copied into a response header, a log line, a redirect or an
upstream request cannot inject a header or a request (CWE-113, CWE-93).
Source: RFC 9110 §5.5, RFC 9112 §3.2. -/
def R2_request_values_inert : Prop :=
  ∀ (head : Bytes) (r : Request) (h : parseRequest head = .ok r),
    (∀ f ∈ r.headers, ∀ c ∈ f.2, c ≠ 0 ∧ c ≠ 10 ∧ c ≠ 13) ∧
    (∀ host, r.host = some host →
      ∀ c ∈ host, c ≠ 0 ∧ c ≠ 10 ∧ c ≠ 13 ∧ c ≠ 32 ∧ c ≠ 47 ∧ c ≠ 34 ∧ c ≠ 60) ∧
    (∀ q, r.query = some q → ∀ c ∈ q, targetByteOk c = true)

/--PRIMARY SPEC
Every response header block the server writes has exactly one line per header, plus the status line
and the empty line that ends it: header names contain no zero bytes, line breaks, spaces or colons,
and header values contain no zero bytes or line breaks.

**R18. No response splitting.** A rendered response head has exactly one line per header
plus the status line and the empty line: header names are reduced to token bytes and values to
legal field bytes, so no value from a client, a file name or the configuration can add a header
or end the head early.
Source: RFC 9112 §4–§5; CWE-113. primary-spec -/
def R18_no_response_splitting : Prop :=
  ∀ (code : Nat) (hs : List (Bytes × Bytes)),
    (renderHead code hs).count 10 = hs.length + 2 ∧
    (∀ n, ∀ c ∈ cleanName n, c ≠ 0 ∧ c ≠ 10 ∧ c ≠ 13 ∧ c ≠ 32 ∧ c ≠ 58) ∧
    (∀ v, ∀ c ∈ cleanValue v, c ≠ 0 ∧ c ≠ 10 ∧ c ≠ 13)

end LeanNginxSpec
