import LeanNginxSpec.Vocabulary
/-!
# Secondary specs: RequestSmuggling

The requirements these primary specs are made of, each stated in full as a `def … : Prop`
with its requirement text (sentence, details, source). The statements are those of
`SRC/LEAN/PROOFS/LeanNginx/Requirements.lean`; the proof of each spec, under the same name in
`SRC/LEAN/PROOFS/LeanNginxProofs/SECONDARY_SPECS/RequestSmuggling.lean`, is that theorem, so Lean checks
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
**R1. A request is accepted only if it is well-formed and its body boundary is unambiguous.**
The method is a token, the version is HTTP/1.0 (minor 0) or HTTP/1.1–1.9 (minor 1: a higher
minor version is treated as the highest one supported, RFC 9110 §2.5; `parseVersion` exactly,
R41), every field name is a token (stored in
lower case) and every value is made of legal field bytes. The request is exactly what its head
says: the request line split at single spaces (the target without its fragment, `#…`, which
RFC 3986 §3.5 keeps out of requests and nginx drops), then one field per line, in order, nothing
dropped, merged or invented. A request with `Transfer-Encoding` is accepted only if it is
HTTP/1.1, carries no `Content-Length` and lists exactly one coding, `chunked` (its body is then
read as R34 says); every other request with `Transfer-Encoding` is refused. Every
`Content-Length` a request carries states the length the server uses, and without one (and
without chunked) the body is empty, so a front proxy and this server cannot disagree about where
the request ends (request smuggling, CWE-444). `Host`, `Authorization`, the conditional fields and `Expect` occur at most
once (nginx: "client sent duplicate header line"), and an HTTP/1.1 request has exactly one
`Host`.
Source: RFC 9112 §2–§6.3, §3.2; nginx `ngx_http_process_unique_header_line`.
-/
def R1_request_head : Prop :=
  ∀ (head : Bytes) (r : Request) (h : parseRequest head = .ok r),
    isToken r.method = true ∧ r.minor ≤ 1 ∧
    (∀ f ∈ r.headers, isToken f.1 = true ∧ validValue f.2 = true ∧ lowerB f.1 = f.1) ∧
    (∃ line rest v thost, headLines head = line :: rest ∧
      (∃ t, splitOnByte 32 line = [r.method, t, v] ∧ r.target = dropFragment t) ∧ parseVersion v = .ok r.minor ∧
      parseTarget r.target = .ok (thost, r.path, r.query) ∧ rest.mapM parseField = some r.headers) ∧
    (r.chunked = false → headerVals r.headers b!"transfer-encoding" = []) ∧
    (r.chunked = true → r.minor = 1 ∧ headerVals r.headers b!"content-length" = [] ∧
      teCodings r.headers = [b!"chunked"]) ∧
    (∀ v ∈ headerVals r.headers b!"content-length", parseNat? v = some r.contentLength) ∧
    (headerVals r.headers b!"content-length" = [] → r.contentLength = 0) ∧
    (∀ n ∈ singletonFields, (headerVals r.headers n).length ≤ 1) ∧
    (r.minor = 1 → ∃ hv, headerVals r.headers b!"host" = [hv])

/--SECONDARY SPEC
**R30. Where a request ends is decided once, and as a front proxy decides it.** When `frame`
says a request is ready, the buffer is exactly: empty-line bytes (CR/LF, ignored before a request,
RFC 9112 §2.2), the head, the empty line that ends it (LF LF or LF CR LF; no earlier empty line
ends it), a body of exactly `Content-Length` bytes within the limit, and the rest, where the next
request starts; the head parses to the request (R1); a chunked body is framed as R34 says. Scanning only the newly read bytes gives the
same verdict as scanning the whole buffer. Every other verdict that answers is a refusal that
closes the connection: a head too large (`tooLarge`, which the shell answers with `tooLargeCode`:
414 when the request line itself is longer than `maxTarget`, else 431; R38), 413 (body over the
limit), or the head's own parse error. The connection stays open exactly when `keepalive_timeout` is not 0, the client asked for
keep-alive, the status leaves the stream in order and the response was completely framed; the
`Connection` header says what the server decided when it wrote the head (`keepalive_timeout 0`
always says `close`); a relayed body that ends early (the other server closes before the length
its head gave) closes the connection, whatever the head said (R42c), since a streaming proxy has
written the head before it can know.
The shell's loop asks `frame` only through `connStep`, which cuts the buffer at these positions;
that the requests it answers on a connection are consecutive wires of the stream is R42a.
Source: RFC 9112 §2.2, §6.3, §9.3, §9.6; CWE-444 (request smuggling).
-/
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
      frame buf k mb = .tooLarge ∨ code = 413 ∨ ∃ hs he, frame buf k mb = .bad code hs he ∧
        parseRequest (buf.data.toList.extract hs he) = .error code) ∧
    (∀ buf, tooLargeCode buf = 414 ∨ tooLargeCode buf = 431) ∧
    (∀ ka req code complete,
      (keepAfter ka req code complete = true ↔
        ka ≠ 0 ∧ req.keepAlive = true ∧ code ∉ closesStream ∧ complete = true) ∧
      (ka = 0 → connHeader (keepAfter ka req code complete) = (b!"Connection", b!"close"))) ∧
    connHeader true = (b!"Connection", b!"keep-alive") ∧
    connHeader false = (b!"Connection", b!"close")

/--SECONDARY SPEC
**R34. A chunked request body ends exactly where the grammar says, and the proxy forwards it
with its length.** A request may be chunked only on HTTP/1.1, with `chunked` as its one coding
and no `Content-Length`; `Transfer-Encoding` on HTTP/1.0 or with `Content-Length`, chunked not
last or twice is 400, another coding before chunked is 501, and each closes the connection. The
head of a chunked request is framed as any other (R30) and the request is what the head parses
to; it stays the same whatever bytes follow the head (chunks, extensions, trailer section, next
requests), so no trailer field is ever one of its fields or changes it. The decoder is strict and exact: every well-formed chunked body (sizes of 1–16 hex
digits, extensions and trailer fields per the grammar, every line ending in CR LF) is read whole,
whatever follows it, and decodes to its chunks' data, extensions and trailer ignored (complete);
whatever it accepts is such a body, so a bare LF, a bare CR, a malformed size, extension or
trailer line is refused (sound); two well-formed bodies that start the same stream are the same
bytes, so its end is the only one the grammar allows (CWE-444); it never looks past that end,
and a refusal stays a refusal whatever follows. The body limit (`client_max_body_size`) holds
at every point, counting the declared size of the chunk being read before its data arrives
(413). Reading piece by piece gives what reading the whole stream gives. Towards the upstream
(HTTP/1.0), the decoded body is sent with exactly one `Content-Length`, its length, and no
`Transfer-Encoding`, in the fields the shell sends (`proxyPlan`'s; `proxy_set_header` cannot set
either field); an HTTP/1.0 upstream response that carries `Transfer-Encoding` is refused
(502), not decoded. The shell's loop (`Main.readChunked`) feeds the pieces through `chunkNext`
and continues with the rest it gives: R42a proves the request's wire ends where the decoder
says over any pieces, R42b its bounds and deadlines; upstream chunked bodies are decoded by the
same decoder (R42c). Bodies are held in memory (at most `maxBodyBuffered`).
Source: RFC 9112 §6.1, §6.3, §7.1, §7.1.1, §7.1.2; RFC 9110 §5.6.1; nginx `client_max_body_size`,
"client sent unknown Transfer-Encoding"; CWE-444.
-/
def R34_chunked_requests : Prop :=
    (∀ head r, parseRequest head = .ok r → r.chunked = true →
      r.minor = 1 ∧ headerVals r.headers b!"content-length" = [] ∧
        teCodings r.headers = [b!"chunked"] ∧ r.contentLength = 0) ∧
    (∀ minor hs, headerVals hs b!"transfer-encoding" ≠ [] →
      (minor = 0 ∨ headerVals hs b!"content-length" ≠ [] ∨
        (teCodings hs).getLast? ≠ some b!"chunked") → bodyFraming minor hs = .error 400) ∧
    (∀ minor hs e, bodyFraming minor hs = .error e → (e = 400 ∨ e = 501) ∧ e ∈ closesStream) ∧
    (∀ buf k mb req hs he bs, frame buf k mb = .chunked req hs he bs →
      let l := buf.data.toList
      l = l.take hs ++ l.extract hs he ++ l.extract he bs ++ l.drop bs ∧
      (l.extract he bs = [10, 10] ∨ l.extract he bs = [10, 13, 10]) ∧
      parseRequest (l.extract hs he) = .ok req ∧ req.chunked = true ∧ bs ≤ buf.size) ∧
    (∀ buf k mb req hs he bs, frame buf k mb = .chunked req hs he bs →
      ∀ d, frame (buf.extract 0 bs ++ d) k mb = .chunked req hs he bs) ∧
    (∀ limit cs zs x tr rest, chunkedOk cs zs x tr = true →
      chunkFeed limit .start 0 (chunkedWire cs zs x tr ++ rest) =
        (if (cs.flatMap Chunk.data).length ≤ limit then .done (chunkedWire cs zs x tr).length
         else .tooBig, cs.flatMap Chunk.data)) ∧
    (∀ limit l body used, chunkFeed limit .start 0 l = (.done used, body) →
      used ≤ l.length ∧ body.length ≤ limit ∧
        ∃ cs zs x tr, chunkedOk cs zs x tr = true ∧ l.take used = chunkedWire cs zs x tr ∧
          body = cs.flatMap Chunk.data) ∧
    (∀ cs₁ zs₁ x₁ tr₁ cs₂ zs₂ x₂ tr₂ (r₁ r₂ : Bytes),
      chunkedOk cs₁ zs₁ x₁ tr₁ = true → chunkedOk cs₂ zs₂ x₂ tr₂ = true →
      chunkedWire cs₁ zs₁ x₁ tr₁ ++ r₁ = chunkedWire cs₂ zs₂ x₂ tr₂ ++ r₂ →
      chunkedWire cs₁ zs₁ x₁ tr₁ = chunkedWire cs₂ zs₂ x₂ tr₂ ∧
        cs₁.flatMap Chunk.data = cs₂.flatMap Chunk.data) ∧
    (∀ limit st total l body used, chunkFeed limit st total l = (.done used, body) →
      ∀ r, chunkFeed limit st total (l.take used ++ r) = (.done used, body)) ∧
    (∀ limit st total l, (chunkFeed limit st total l).1 = .bad →
      ∀ r, (chunkFeed limit st total (l ++ r)).1 = .bad) ∧
    (∀ limit st total l st' total' out, chunkFeed limit st total l = (.more st' total', out) →
      total' = total + out.length ∧ total' + st'.pending ≤ limit) ∧
    (∀ limit st total a b st' total' o₁, chunkFeed limit st total a = (.more st' total', o₁) →
      chunkFeed limit st total (a ++ b) =
        ((chunkFeed limit st' total' b).1.after a.length, o₁ ++ (chunkFeed limit st' total' b).2)) ∧
    (∀ pseudo minor m host hs n look sets fs,
      proxyPlan pseudo minor m host hs n look sets = .forward fs →
      fs.filter (fun f => wireName f.1 == b!"transfer-encoding") = [] ∧
      fs.filter (fun f => wireName f.1 == b!"content-length") =
        if n > 0 || needsLength m then [(b!"Content-Length", decDigits n)] else []) ∧
    (∀ head code hs, isPrefixB b!"HTTP/1.0" head = true →
      parseUpstreamHead head = some (code, hs) → 200 ≤ code →
      headerVals hs b!"transfer-encoding" ≠ [] → upstreamVerdict head = .bad)

/--SECONDARY SPEC
**R42a. No request smuggling: every request the connection loop answers is exactly the next
bytes of the stream, and the next request starts right after its body.** `Main.connLoop` only does
I/O around `connStep`, which decides every position (the shell reads while it says `readHead` or
`readBody`, answers `serve` and continues with exactly its `rest`, reads a chunked body with
`chunkNext` and continues with the rest that gives, and sends `refuse` and closes). Whatever bytes a
client sends on one connection, the requests answered while the connection stays open are, in
order, consecutive wires of the stream (`pipeline`, `PipelineWire`): each is empty-line bytes, a
head that parses to the request (R1), its empty line, and its body as its own framing delimits it
— exactly `Content-Length` bytes, which are the body the answer gets, or a well-formed chunked
encoding (R34), whose data is the body — so the next request is never read from where the body
starts or from inside it. The same holds step by step: an answered request is the bytes before
`rest`; a chunked body read over any pieces ends where the grammar says and the loop continues
with what follows; a pending `Content-Length` body is waited for and then the same request is
answered with the body ending exactly where it said. Scanning only the newly read bytes gives the
same step, and the invariant that makes it so holds after every read. Conflicting framing is
refused: a head with a well-formed request line and field lines that carries both
`Transfer-Encoding` and `Content-Length`, or two different `Content-Length` values, is 400, and
when the first empty line of the buffer ends a head that `parseRequest` refuses, the loop refuses
with that status; every refusal has a status in `closesStream` and the connection is closed (the
step has no rest to continue with).
That the shell's loops (`Shell.connLoop`, `readStep`, `readBody`, `readChunked`) do the I/O the
step says and start every request at position 0 is R43 (over the model of the effects).
Source: RFC 9112 §2.2, §6.1, §6.3, §9.3.2; CWE-444 (request smuggling).
-/
def R42a_connection_loop : Prop :=
    (∀ mb n buf, PipelineWire (pipeline mb n buf).1 buf.data.toList (pipeline mb n buf).2.data.toList) ∧
    (∀ buf k mb req line body rest, connStep buf k mb = .serve req line body rest →
      ∃ w, buf.data.toList = w ++ rest.data.toList ∧ RequestWire req body.data.toList w) ∧
    (∀ buf k mb req line piece ps body rest, connStep buf k mb = .chunked req line piece →
      chunkLoop mb .start 0 (piece :: ps) = some (body, rest) →
      ∃ j w, buf.data.toList ++ (ps.take j).flatMap (·.data.toList) = w ++ rest.data.toList ∧
        RequestWire req body w) ∧
    (∀ buf d k mb req need, NoEndBefore buf k → connStep buf k mb = .readBody req need →
      need ≤ (buf ++ d).size →
      ∃ line, connStep (buf ++ d) 0 mb =
        .serve req line ((buf ++ d).extract (need - req.contentLength) need)
          ((buf ++ d).extract need (buf ++ d).size)) ∧
    (∀ buf k mb, NoEndBefore buf k → connStep buf k mb = connStep buf 0 mb) ∧
    (∀ buf d k mb k', NoEndBefore buf k → connStep buf k mb = .readHead k' →
      NoEndBefore (buf ++ d) k') ∧
    (∀ head line rest m t v minor x fields, headLines head = line :: rest →
      splitOnByte 32 line = [m, t, v] → isToken m = true → parseVersion v = .ok minor →
      parseTarget (dropFragment t) = .ok x → parseFields rest = some fields →
      ((headerVals fields b!"transfer-encoding" ≠ [] ∧ headerVals fields b!"content-length" ≠ []) ∨
        (∃ a b, a ∈ headerVals fields b!"content-length" ∧
          b ∈ headerVals fields b!"content-length" ∧ a ≠ b)) →
      parseRequest head = .error 400) ∧
    (∀ buf k mb he bs c, findHeadEndFrom buf (max (skipNL buf 0) k) = some (he, bs) →
      he ≤ maxHead → parseRequest (buf.extract (skipNL buf 0) he).data.toList = .error c →
      connStep buf k mb = .refuse c false none (firstLine (buf.extract (skipNL buf 0) he))) ∧
    (∀ buf k mb code ho req line, connStep buf k mb = .refuse code ho req line →
      code ∈ closesStream)

end LeanNginxSpec
