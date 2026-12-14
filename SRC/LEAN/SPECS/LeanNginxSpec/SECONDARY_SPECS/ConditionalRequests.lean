import LeanNginxSpec.Vocabulary
/-!
# Secondary specs: ConditionalRequests

The requirements these primary specs are made of, each stated in full as a `def … : Prop`
with its requirement text (sentence, details, source). The statements are those of
`SRC/LEAN/PROOFS/LeanNginx/Requirements.lean`; the proof of each spec, under the same name in
`SRC/LEAN/PROOFS/LeanNginxProofs/SECONDARY_SPECS/ConditionalRequests.lean`, is that theorem, so Lean checks
on every build that the two statements are the same.
-/

set_option linter.unusedVariables false

namespace LeanNginxSpec
open LeanNginx LeanNginx.Proofs
open LeanNginx.Spec (securityNames)
open LeanNginx.Spec (rfcFileAnswer rfcStep3 rfcStep4 rfcStep5)
open LeanNginx.Spec (nginxSelect)
open LeanNginx.Model (Sat World Snap mops clientLink mAccept mLink run Chan Ev Rx)
open LeanNginx.Spec (ConnTrace PlainOnTls Clean txData ProxyTrace ProxyOnTrace reqBytes)
open LeanNginx.Spec (Exchange continueEv rxData tlsPlan closeNotify)
open LeanNginx.Spec (argOf LocHeadText hackmeConf serverView ImfFixdate)
open LeanNginx.Spec (Unsupported)
open LeanNginx.Spec (FieldLineRfc TokenRfc FieldValueRfc TCharRfc FieldVCharRfc)
open LeanNginx.Spec (LimLog FreeLog pauseLog limTransRun)
open LeanNginx.Spec (WRec wireOf appData IsKU linkProg)

/--SECONDARY SPEC
**R21. 304 Not Modified only when the client's copy is current.** A file is answered 304 only
for GET or HEAD, and only when `If-None-Match` lists its entity tag (weak comparison: `W/` is
ignored on both sides) or `*`, or, without `If-None-Match`, when the file was not modified after
the `If-Modified-Since` date (any of the three HTTP-date formats; an invalid date is ignored).
Equal ETags mean equal size and equal modification time in whole seconds (a time before 1970
counts as 0), so a file whose size changed, or that was modified in a later second, never matches
an old tag; a change that keeps the size within the same second does (nginx's ETag has the same
resolution).
R37 gives the whole order of evaluation, including when a 304 is sent.
Source: RFC 9110 §8.8.3, §13.1.2, §13.1.3, §13.2.2.
-/
def R21_not_modified : Prop :=
    (∀ (req : Request) (size : Nat) (tag : Bytes) (lm now : Int),
      fileAnswer req size tag lm now = .notModified →
      (req.method = b!"GET" ∨ req.method = b!"HEAD") ∧
      ((∃ inm, header? req.headers b!"if-none-match" = some inm ∧ etagMatches inm tag = true) ∨
       (header? req.headers b!"if-none-match" = none ∧
         ∃ d, (header? req.headers b!"if-modified-since").bind parseHttpDate = some d ∧ lm ≤ d))) ∧
    (∀ inm tag, etagMatches inm tag = true ↔
      ∃ t ∈ tagList inm, opaqueTag t = opaqueTag tag ∨ t = b!"*") ∧
    (∀ (s s' : Nat) (m m' : Int), etag s m = etag s' m' → s = s' ∧ m.toNat = m'.toNat)

/--SECONDARY SPEC
**R37. Preconditions are evaluated in the order RFC 9110 §13.2.2 gives.** For a file, the
server's answer (`fileAnswer`) is exactly the RFC's algorithm written out step by step
(`rfcFileAnswer`), for every request, size, entity tag and modification time: an unsatisfiable
range on a GET is 416 before any precondition (§13.2.1: preconditions are ignored when the answer
without them would not be 2xx); `If-Match` (strong comparison, `*` holds), or without it a valid
`If-Unmodified-Since` (the file not modified after the date), failing is 412; then
`If-None-Match` (weak comparison, `*` matches) matching is 304 for GET and HEAD and 412 otherwise;
without it, for GET and HEAD, a valid `If-Modified-Since` the file was not modified after is 304;
then `If-Range` decides whether the range is sent: it holds for an entity tag strongly equal to
the file's, or for an HTTP-date equal to the `Last-Modified` time when that time is a strong
validator, at least one second before the response's `Date` (§13.1.5, §8.8.2.2); a file modified
in the current second never satisfies a date `If-Range`, so the whole file is sent. Dates are read in all three HTTP-date formats,
and every date the server writes reads back as its instant. The status of a file response is this
answer's. A 304 carries the `Last-Modified`, entity tag, `Vary` and `add_header` fields its 200
carries: the weak tag,
and `Vary: Accept-Encoding` under `gzip_vary on`, when the 200 would be compressed. A `return`
text or listing answered 200 has no validators: an `If-Match` without `*` is 412,
`If-None-Match: *` is 304 for GET and HEAD (412 otherwise), the date fields are ignored, and
everything else is answered as before.
Not covered: proxied answers are not evaluated (they are forwarded, §13.2.1); answers other than
200 ignore preconditions; entity-tag lists are split at every comma, so a tag that contains a
comma never matches; `If-Modified-Since` is the RFC's "not modified since" (nginx's
`if_modified_since before`), not nginx's default exact comparison.
Source: RFC 9110 §5.6.7, §8.8.3.2, §13.1.1–§13.1.5, §13.2.1, §13.2.2, §15.4.5.
-/
def R37_preconditions : Prop :=
    (∀ (req : Request) (size : Nat) (tag : Bytes) (lm now : Int),
      fileAnswer req size tag lm now = rfcFileAnswer req size tag lm now) ∧
    (∀ t : Int, 0 ≤ t → t < 253402300800 → parseHttpDate (httpDate t) = some t) ∧
    parseHttpDate b!"Sun, 06 Nov 1994 08:49:37 GMT" = some 784111777 ∧
    parseHttpDate b!"Sunday, 06-Nov-94 08:49:37 GMT" = some 784111777 ∧
    parseHttpDate b!"Sun Nov  6 08:49:37 1994" = some 784111777 ∧
    (∀ (req : Request) (mime : Bytes) (size : Nat) (mtime now : Int) (tag : Bytes),
      (fileResponse req mime size mtime now tag).status =
        match fileAnswer req size tag (lastModified mtime now) now with
        | .whole => 200 | .part _ _ => 206 | .multi _ => 206 | .unsat => 416 | .notModified => 304
        | .failed => 412) ∧
    (∀ (types : List (Bytes × Bytes)) (req : Request) (path : Bytes) (size : Nat) (mtime now : Int)
      (eff : Settings) (hs : List (Bytes × Bytes)) (body : Option (Nat × Nat)),
      filePlan types req path size mtime now eff none = .plain 304 hs body →
      ∃ mime, let gz := gzipApplies eff req mime size
        body = none ∧
        fileAnswer req size (fileTag (gz || sameSecond mtime now) size mtime) (lastModified mtime now) now = .notModified ∧
        (b!"ETag", fileTag (gz || sameSecond mtime now) size mtime) ∈ hs ∧
        (b!"Last-Modified", httpDate (lastModified mtime now)) ∈ hs ∧
        (∀ f ∈ fileVary gz (eff.gzipVary.getD false), f ∈ hs) ∧
        ∀ f ∈ addFor (eff.addHeaders.getD []) 200, f ∈ hs) ∧
    (∀ (size : Nat) (mtime : Int) (vary : Bool),
      fileTag true size mtime = weakEtag (etag size mtime) ∧ fileTag false size mtime = etag size mtime ∧
      fileVary false vary = [] ∧ (fileVary true vary = [(b!"Vary", b!"Accept-Encoding")] ↔ vary = true)) ∧
    (∀ (m : Bytes) (hs : List (Bytes × Bytes)),
      preconditions m hs none none =
        if (match header? hs b!"if-match" with
            | some v => (tagList v).contains b!"*" | none => true) = false then .failed
        else if (match header? hs b!"if-none-match" with
            | some v => (tagList v).contains b!"*" | none => false) then
          (if m == b!"GET" || m == b!"HEAD" then .notModified else .failed)
        else .proceed) ∧
    (∀ (h : HttpConf) (req : Request),
      (∀ ct body ex, condFinal h req (.simple 200 ct body ex) =
        match condOutcome req with
        | .proceed => .simple 200 ct body ex
        | .notModified => .simple 304 ct [] ex
        | .failed => errorFinal h 412 []) ∧
      (∀ dir uri ex, condFinal h req (.listing dir uri 200 ex) =
        match condOutcome req with
        | .proceed => .listing dir uri 200 ex
        | .notModified => .simple 304 b!"text/html" [] ex
        | .failed => errorFinal h 412 []) ∧
      (∀ p size mtime eff err, condFinal h req (.file p size mtime eff err) = .file p size mtime eff err) ∧
      (∀ code ct body ex, code ≠ 200 →
        condFinal h req (.simple code ct body ex) = .simple code ct body ex))

/--SECONDARY SPEC
**R47. Dates are IMF-fixdates, other range units are ignored, proxied answers are not
evaluated.** Every date the server writes (`httpDate`, for every second from 1970 to the end of
9999) matches RFC 9110's IMF-fixdate grammar, written out from the RFC (`ImfFixdate`: day name,
comma, space, two-digit day, space, month name, space, four-digit year, space, `hh:mm:ss`, space,
`GMT`; no other whitespace). A `Range` field whose unit (what comes before its first `=`) is not
`bytes` in any mix of case is ignored: the whole file is answered. `condFinal`, the precondition step `answerRequest` applies, leaves a
proxied answer as it is (a gateway forwards the conditional fields and does not evaluate them).
Source: RFC 9110 §5.6.7, §13.2.1, §14.2.
-/
def R47_rfc_musts : Prop :=
    (∀ t : Int, 0 ≤ t → t < 253402300800 → ImfFixdate (httpDate t)) ∧
    (∀ size spec, (∀ u r, spec = u ++ 61 :: r → 61 ∉ u → lowerB u ≠ b!"bytes") →
      resolveRange size spec = .full) ∧
    (∀ h req up t m fb adds sets v,
      condFinal h req (.proxy up t m fb adds sets v) = .proxy up t m fb adds sets v)

/--SECONDARY SPEC
**R49. All three date formats are read, and entity-tag lists are split as the grammar says.**
`If-Modified-Since`, `If-Unmodified-Since` and `If-Range` dates are read in IMF-fixdate, RFC 850
and asctime form (the RFC's example gives the same instant in all three); an RFC 850 two-digit
year is 1970–2069, never more than 50 years ahead of a clock from 2019 on. In `If-Match` and
`If-None-Match` a comma inside a quoted tag belongs to the tag (`etagc` allows it), weak tags keep
`W/`, empty elements are dropped. An `If-Range` date is compared with the file's date (R37).
Source: RFC 9110 §5.6.7 (MUST accept all three formats), §8.8.3, §13.1.5.
-/
def R49_dates_and_tags : Prop :=
    parseHttpDate b!"Sun, 06 Nov 1994 08:49:37 GMT" = some 784111777 ∧
    parseHttpDate b!"Sunday, 06-Nov-94 08:49:37 GMT" = some 784111777 ∧
    parseHttpDate b!"Sun Nov  6 08:49:37 1994" = some 784111777 ∧
    (∀ yy, yy < 100 → 1970 ≤ rfc850Year yy ∧ rfc850Year yy ≤ 2069) ∧
    tagList b!"\"a,b\", W/\"c\"" = [b!"\"a,b\"", b!"W/\"c\""]

/--SECONDARY SPEC
**R71. Weak tags for files changed this second, `Vary` on a 206, conditionals only where a
representation is selected, after the normal checks, and no connection-specific field from the
configuration.** RFC 9110 §8.8.1/§8.8.3: a tag built from a one-second modification time is only
a strong validator once that second is over: a file whose modification time is the current
second (or later) gets `W/"…"` (nginx sends it strong); an older file's uncompressed answer keeps
nginx's strong tag. §15.3.7: a 206 carries the `Vary` field the 200 to the request without `Range`
would carry (`Vary: Accept-Encoding` with `gzip_vary on` where the 200 would be compressed), for
one range and for several, besides `ETag` and `Last-Modified` (and `Date`, R43). §13.2.1: for
CONNECT, OPTIONS and TRACE, which select no representation, the conditional fields are ignored:
the answer is the same whatever fields but `Authorization` the request has; preconditions are
evaluated after the server's normal checks: routing, limits, `allow`/`deny` and `auth_basic`
read no field but `Authorization` (`serveRequest`), the in-memory preconditions are applied to
their outcome only (`condFinal` changes only a 200), and a file's only once it was selected (R37).
§7.6.1: `add_header` cannot add `Connection`, `Keep-Alive`, `TE`, `Upgrade`, `Transfer-Encoding`
or `Proxy-Connection` (`nginx -t` refuses them, R28), the upstream's are not relayed (R31), and
the server writes only `Connection` of them.
Source: RFC 9110 §7.6.1, §8.8.1, §8.8.3, §13.2.1, §15.3.7.
-/
def R71_rfc_round3 : Prop :=
    (∀ (gz : Bool) (size : Nat) (mtime now : Int), now ≤ mtime →
      fileTag (gz || sameSecond mtime now) size mtime = weakEtag (etag size mtime)) ∧
    (∀ (size : Nat) (mtime now : Int), mtime < now →
      fileTag (false || sameSecond mtime now) size mtime = etag size mtime) ∧
    (∀ (types : List (Bytes × Bytes)) (req : Request) (path : Bytes) (size : Nat) (mtime now : Int)
      (eff : Settings) (st : Nat) (hs : List (Bytes × Bytes)) (body : Option (Nat × Nat)),
      filePlan types req path size mtime now eff none = .plain st hs body →
      ∃ mime, let gz := gzipApplies eff req mime size
        let fr := fileResponse req mime size mtime now (fileTag (gz || sameSecond mtime now) size mtime)
        st = fr.status ∧
        hs = fr.headers ++ (if fr.status == 304 then fileVary gz (eff.gzipVary.getD false)
            else if fr.status == 206 then
              fileVary (gzipApplies eff (withoutRange req) mime size) (eff.gzipVary.getD false)
            else []) ++
          addFor (eff.addHeaders.getD []) fr.status ∧
        body = (if req.method == b!"HEAD" then none else fr.body)) ∧
    (∀ (types : List (Bytes × Bytes)) (req : Request) (path : Bytes) (size : Nat) (mtime now : Int)
      (eff : Settings) (m : Bytes) (sz : Nat) (hs : List (Bytes × Bytes)) (ps : List (Nat × Nat)) (sb : Bool),
      filePlan types req path size mtime now eff none = .multipart m sz hs ps sb →
      ∃ mime, ∀ f ∈ fileVary (gzipApplies eff (withoutRange req) mime size) (eff.gzipVary.getD false),
        f ∈ hs) ∧
    (∀ (h : HttpConf) (port : Nat) (tls : Bool) (sni : Option Bytes) (req : Request)
      (vars : Server → Vars) (users : Bytes → List (Bytes × Bytes)) (hs : List (Bytes × Bytes)),
      noSelection req.method = true →
      header? hs b!"authorization" = header? req.headers b!"authorization" →
      answerRequest h port tls sni { req with headers := hs } vars users =
        answerRequest h port tls sni req vars users) ∧
    (noSelection b!"CONNECT" = true ∧ noSelection b!"OPTIONS" = true ∧ noSelection b!"TRACE" = true ∧
      noSelection b!"GET" = false ∧ noSelection b!"HEAD" = false ∧ noSelection b!"POST" = false) ∧
    (∀ (h : HttpConf) (port : Nat) (req : Request) (vars : Server → Vars)
      (users : Bytes → List (Bytes × Bytes)) (hs : List (Bytes × Bytes)),
      header? hs b!"authorization" = header? req.headers b!"authorization" →
      serveRequest h port { req with headers := hs } vars users = serveRequest h port req vars users) ∧
    (∀ (h : HttpConf) (req : Request) (code : Nat) (ct body : Bytes) (ex : List (Bytes × Bytes)),
      code ≠ 200 → condFinal h req (.simple code ct body ex) = .simple code ct body ex) ∧
    (∀ n ∈ [b!"connection", b!"keep-alive", b!"te", b!"upgrade", b!"transfer-encoding",
      b!"proxy-connection"], n ∈ framingHeaders)

end LeanNginxSpec
