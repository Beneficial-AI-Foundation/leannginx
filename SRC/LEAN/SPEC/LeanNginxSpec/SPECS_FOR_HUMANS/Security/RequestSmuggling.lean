import SPEC.LeanNginxSpec.Vocabulary

/-!
# Security: Request smuggling

Request smuggling: the server and any proxy in front of it agree on where each request starts and
ends.
-/

set_option linter.unusedVariables false

namespace LeanNginxSpec
open LeanNginx LeanNginx.Proofs

/--PRIMARY SPEC
A request is accepted only if it is well formed: a valid method, HTTP version 1.0 or 1.1, and valid
header names and values. The server reads it exactly as written (nothing dropped, merged or
invented), refuses any request that uses Transfer-Encoding, takes the body length from Content-
Length (no Content-Length means no body), and accepts at most one Host, Authorization, conditional
or Expect header, with exactly one Host for HTTP/1.1.

**R1. A request is accepted only if it is well-formed and its body boundary is unambiguous.**
The method is a token, the version is HTTP/1.0 or 1.1, every field name is a token (stored in
lower case) and every value is made of legal field bytes. The request is exactly what its head
says: the request line split at single spaces, then one field per line, in order, nothing
dropped, merged or invented. A request with `Transfer-Encoding` is refused (411); every
`Content-Length` it carries states the length the server uses, and without one the body is empty,
so a front proxy and this server cannot disagree about where the request ends (request
smuggling, CWE-444). `Host`, `Authorization`, the conditional fields and `Expect` occur at most
once (nginx: "client sent duplicate header line"), and an HTTP/1.1 request has exactly one
`Host`.
Source: RFC 9112 §2–§6.3, §3.2; nginx `ngx_http_process_unique_header_line`. primary-spec -/
def R1_request_head : Prop :=
  ∀ (head : Bytes) (r : Request) (h : parseRequest head = .ok r),
    isToken r.method = true ∧ r.minor ≤ 1 ∧
    (∀ f ∈ r.headers, isToken f.1 = true ∧ validValue f.2 = true ∧ lowerB f.1 = f.1) ∧
    (∃ line rest v thost, headLines head = line :: rest ∧
      splitOnByte 32 line = [r.method, r.target, v] ∧ parseVersion v = .ok r.minor ∧
      parseTarget r.target = .ok (thost, r.path, r.query) ∧ rest.mapM parseField = some r.headers) ∧
    headerVals r.headers b!"transfer-encoding" = [] ∧
    (∀ v ∈ headerVals r.headers b!"content-length", parseNat? v = some r.contentLength) ∧
    (headerVals r.headers b!"content-length" = [] → r.contentLength = 0) ∧
    (∀ n ∈ singletonFields, (headerVals r.headers n).length ≤ 1) ∧
    (r.minor = 1 → ∃ hv, headerVals r.headers b!"host" = [hv])

/--PRIMARY SPEC
When the server decides a request is complete, the bytes it read are exactly: blank lines allowed
before a request, a header block that reads as the request, the empty line that ends it (no earlier
one), a body of exactly the stated length within the configured limit, and the start of the next
request; reading the data in smaller pieces gives the same decision. Any other answer is 431
(header block too large), 413 (body too large) or the header block's own error. The connection
stays open exactly when keep-alive is configured and asked for, the status leaves the connection in
order and the response was complete, and the Connection header says so.

**R30. Where a request ends is decided once, and as a front proxy decides it.** When `frame`
says a request is ready, the buffer is exactly: empty-line bytes (CR/LF, ignored before a request,
RFC 9112 §2.2), the head, the empty line that ends it (LF LF or LF CR LF; no earlier empty line
ends it), a body of exactly `Content-Length` bytes within the limit, and the rest, where the next
request starts; the head parses to the request (R1). Scanning only the newly read bytes gives the
same verdict as scanning the whole buffer. Every other verdict that answers is a refusal that
closes the connection: 431 (head too large), 413 (body over the limit), or the head's own parse
error. The connection stays open exactly when `keepalive_timeout` is not 0, the client asked for
keep-alive, the status leaves the stream in order and the response was completely framed; the
`Connection` header says what the server does (`keepalive_timeout 0` always says `close`).
Source: RFC 9112 §2.2, §6.3, §9.3, §9.6; CWE-444 (request smuggling). primary-spec -/
def R30_framing : Prop :=
    (∀ buf k mb req hs he bs be, frame buf k mb = .ready req hs he bs be →
      let l := buf.data.toList
      l = l.take hs ++ l.extract hs he ++ l.extract he bs ++ l.extract bs be ++ l.drop be ∧
      (∀ c ∈ l.take hs, c = 10 ∨ c = 13) ∧
      (l.extract he bs = [10, 10] ∨ l.extract he bs = [10, 13, 10]) ∧
      parseRequest (l.extract hs he) = .ok req ∧
      (l.extract bs be).length = req.contentLength ∧ req.contentLength ≤ mb ∧ be ≤ buf.size ∧
      ∀ j, max hs k ≤ j → j < he → headEndAt buf j = none) ∧
    (∀ buf k mb, NoEndBefore buf k → frame buf k mb = frame buf 0 mb) ∧
    (∀ buf k mb code, (frame buf k mb).rejectCode = some code →
      code = 431 ∨ code = 413 ∨ ∃ hs he, frame buf k mb = .bad code hs he ∧
        parseRequest (buf.data.toList.extract hs he) = .error code) ∧
    (∀ ka req code complete,
      (keepAfter ka req code complete = true ↔
        ka ≠ 0 ∧ req.keepAlive = true ∧ code ∉ closesStream ∧ complete = true) ∧
      (ka = 0 → connHeader (keepAfter ka req code complete) = (b!"Connection", b!"close"))) ∧
    connHeader true = (b!"Connection", b!"keep-alive") ∧
    connHeader false = (b!"Connection", b!"close")

end LeanNginxSpec
