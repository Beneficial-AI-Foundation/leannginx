import SPEC.LeanNginxSpec.Vocabulary
-- R22 states lean-zip's round trip with lean-zip's own `decompressSingle` (defined in its spec module).
import Zip.Spec.GzipCorrect

/-!
# Correctness: Responses

Responses: status codes, lengths, ranges, caching answers and compression follow the HTTP rules.
-/

set_option linter.unusedVariables false

namespace LeanNginxSpec
open LeanNginx LeanNginx.Proofs

/--PRIMARY SPEC
An in-memory response (a 'return', an error page, a listing) with a status that never has content
(1xx, 204, 304) is its header block alone, with no Content-Length; any other carries a Content-
Length equal to its content's length, and the content follows unless the request was HEAD. Every
file response carries a Content-Length equal to the bytes it sends, and the numbers the server
writes (below 10^18) read back as the numbers it means. A 'return' only gives a status from 200 to
599 or 444, and every error status the routing produces is 400 to 599 unless it comes from a
configured 'return' without text.

**R19. Every response says where it ends, and an error status is an error.** A response with
an in-memory body (`return`, error pages, listings) and a bodyless status (1xx, 204, 304) is its
head alone, with no `Content-Length` and no body; any other carries `Content-Length` equal to its
body length, and the body follows unless the request was HEAD. Every file answer (whole, partial,
or 416) carries a `Content-Length` equal to the bytes that go with it. The decimal numbers the
server writes read back as the numbers it means. `return` only produces 200–599 or 444, and every
error routing produces is a 4xx or 5xx (400, 403, 404, 405, 500, or a `try_files … =code` clamped
to 400–599), unless it is a text-less `return code;`, which answers with the configured code.
Source: RFC 9110 §6.4.1, §8.6, §9.3.2, §15.5.17; RFC 9112 §6.3; nginx `return`, `try_files`.
primary-spec -/
def R19_response_framing : Prop :=
    (∀ head code pre ct body post, bodyless code = true →
      simpleWire head code pre ct body post = renderHead code (pre ++ post)) ∧
    (∀ head code pre ct body post, bodyless code = false →
      simpleWire head code pre ct body post =
        renderHead code (pre ++ [(b!"Content-Type", ct), (b!"Content-Length", decDigits body.length)] ++ post) ++
          (if head then [] else body)) ∧
    (∀ mime size tag lm rr,
      (b!"Content-Length", decDigits (((rangeResponse mime size tag lm rr).body.map (·.2)).getD 0)) ∈
        (rangeResponse mime size tag lm rr).headers) ∧
    (∀ n, n < 10 ^ 18 → parseNat? (decDigits n) = some n) ∧
    (∀ args c t, parseReturn args = .ok (c, t) → (200 ≤ c ∧ c ≤ 599) ∨ c = 444) ∧
    (∀ (h : HttpConf) (sv : Server) (req : Request) (v : Vars) (np : NPath)
      (o : Bytes → Option Kind) (c : Nat), (route h sv req v np).run o = .error c →
      let l := (selectLocation sv.locations np.uri).getD defaultLocation
      (400 ≤ c ∧ c ≤ 599) ∨ sv.ret = some (c, none) ∨ (sv.ret = none ∧ l.ret = some (c, none)))

/--PRIMARY SPEC
The server answers 304 Not Modified exactly when the client's copy is current: an If-None-Match
header decides when present (by comparing ETags), otherwise If-Modified-Since must equal the file's
Last-Modified time. Two files with the same ETag have the same size and modification time, so a
changed file never matches an old tag.

**R21. 304 Not Modified exactly when the client's copy is current.** `If-None-Match` decides
when present (weak comparison, `*` matches); otherwise `If-Modified-Since` must equal the file's
`Last-Modified`. Equal ETags mean equal size and modification time, so a changed file never
matches an old tag.
Source: RFC 9110 §8.8.3, §13.1.2, §13.1.3, §13.2.2. primary-spec -/
def R21_not_modified : Prop :=
    (∀ (req : Request) (tag lm : Bytes), notModified req tag lm = true ↔
      (∃ inm, header? req.headers b!"if-none-match" = some inm ∧ etagMatches inm tag = true) ∨
      (header? req.headers b!"if-none-match" = none ∧
        header? req.headers b!"if-modified-since" = some lm)) ∧
    (∀ (s s' : Nat) (m m' : Int), etag s m = etag s' m' → s = s' ∧ m.toNat = m'.toNat)

/--PRIMARY SPEC
Decompressing what the server's gzip compressor produces gives back the original bytes, for every
input (up to the output limit given to the decompressor) and every compression level (this relies
on lean-zip's proofs, some of which trust Lean's compiled bit-vector checker). The server uses gzip
only when the client accepts gzip, did not ask for a range, 'gzip on' is in effect and the file is
at most the size limit, and a client that lists 'gzip;q=0' is never sent gzip.

**R22. gzip is lossless and only used when it may be.** Decompressing what the gzip encoder
produces gives back the original bytes, for every input and level. A gzip encoding is chosen only
when the client accepts gzip, did not ask for a range, `gzip on` is in effect and the file is at
most `gzipMaxSize` (bounded memory). A client that lists `gzip;q=0` never gets gzip, whatever
else it lists (`*` stands only for codings not named).
Source: RFC 1952; RFC 9110 §8.4, §12.5.3; nginx `gzip`. -/
def R22_gzip : Prop :=
    (∀ (data : ByteArray) (level : UInt8) (maxOut : Nat), data.size ≤ maxOut →
      Zip.Native.GzipDecode.decompressSingle (Zip.Native.GzipEncode.compress data level) maxOut =
        .ok data) ∧
    (∀ eff req mime size, gzipApplies eff req mime size = true →
      acceptsGzip req.headers = true ∧ header? req.headers b!"range" = none ∧
        eff.gzip = some true ∧ size ≤ gzipMaxSize) ∧
    (∀ hs, ∀ i ∈ aeItems hs, i.1 = b!"gzip" → aeRefused i.2 = true → acceptsGzip hs = false)

/--PRIMARY SPEC
A '100 Continue' interim answer is only ever wanted for an HTTP/1.1 client; the error headers of a
405 Method Not Allowed answer include 'Allow: GET, HEAD'; and every login challenge header (401)
has a valid name and value.

**R26. Small RFC MUSTs.** `100 Continue` is only ever wanted for an HTTP/1.1 client
(RFC 9110 §10.1.1). A 405 from routing carries `Allow: GET, HEAD` (§15.5.6). Every `401`
challenge header is a token name with a legal value (§11.6.1).
Source: RFC 9110. -/
def R26_rfc_musts : Prop :=
    (∀ r : Request, r.wants100Continue = true → r.minor = 1) ∧
    (∀ eff : Settings, (b!"Allow", b!"GET, HEAD") ∈ errorExtraHeaders eff 405) ∧
    (∀ eff : Settings, ∀ hv ∈ authChallenge eff, isToken hv.1 = true ∧ validValue hv.2 = true)

end LeanNginxSpec
