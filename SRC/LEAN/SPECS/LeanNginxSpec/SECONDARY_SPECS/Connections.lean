import LeanNginxSpec.Vocabulary
/-!
# Secondary specs: Connections

The requirements these primary specs are made of, each stated in full as a `def … : Prop`
with its requirement text (sentence, details, source). The statements are those of
`SRC/LEAN/PROOFS/LeanNginx/Requirements.lean`; the proof of each spec, under the same name in
`SRC/LEAN/PROOFS/LeanNginxProofs/SECONDARY_SPECS/Connections.lean`, is that theorem, so Lean checks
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
**R41. An unusable request line is refused as soon as it is complete, with the answer the
whole head would get; a method a file location does not know is 501.** If the first line of a
head is refused on its own (`requestLineError`: not `method SP target SP version`, such as
HTTP/0.9's version-less `GET /path`; a method that is not a token; a version or target that does
not parse), every head that begins with that line is refused with the same status, whatever
follows it, and no head the parser accepts begins with such a line. The shell asks `earlyReject`
while the head is incomplete, and it answers only for a first line that has arrived whole, with
that line's status: so such a client is answered at once and not when `client_header_timeout`
runs out. In a server without `return`, a location with neither `return` nor `proxy_pass`
answers a method other than GET and HEAD with 405 when it is one of the nine standard methods
(`knownMethod`) and with 501 otherwise; method names are case-sensitive (`get` is 501).
The version is `parseVersion` exactly: `HTTP/1.0` (minor 0) and `HTTP/1.1` … `HTTP/1.9` (minor
1: RFC 9110 §2.5, a higher minor version is treated as the highest supported), nothing else.
Not covered: that the bytes `earlyReject` reads are the bytes `frame` would later parse is not
proved for the buffer (it is proved for the line and any continuation, as lists of bytes).
Source: RFC 9110 §2.5, §9.1, §15.5.6, §15.6.2; RFC 9112 §2.3, §3.
-/
def R41_request_line_and_method : Prop :=
    (∀ (line rest : Bytes) (e : Nat), (10 : UInt8) ∉ line →
      requestLineError (stripCR line) = some e → parseRequest (line ++ 10 :: rest) = .error e) ∧
    (∀ (head : Bytes) (r : Request) (line : Bytes) (rest : List Bytes),
      headLines head = line :: rest → parseRequest head = .ok r → requestLineError line = none) ∧
    (∀ (buf : ByteArray) (code s e : Nat), earlyReject buf = some (code, s, e) →
      s = skipNL buf 0 ∧ e = lineEnd buf s ∧ e < buf.size ∧
      requestLineError (stripCR (buf.extract s e).data.toList) = some code) ∧
    requestLineError b!"GET /health" = some 400 ∧
    (∀ (h : HttpConf) (sv : Server) (req : Request) (v : Vars) (np : NPath)
      (o : Bytes → Option Kind), sv.ret = none →
      ((selectLocation sv.locations np.uri).getD defaultLocation).ret = none →
      ((selectLocation sv.locations np.uri).getD defaultLocation).proxy = none →
      req.method ≠ b!"GET" → req.method ≠ b!"HEAD" →
      (route h sv req v np).run o = .error (if knownMethod req.method then 405 else 501)) ∧
    (∀ m : Bytes, knownMethod m = true ↔
      m = b!"GET" ∨ m = b!"HEAD" ∨ m = b!"POST" ∨ m = b!"PUT" ∨ m = b!"DELETE" ∨
      m = b!"CONNECT" ∨ m = b!"OPTIONS" ∨ m = b!"TRACE" ∨ m = b!"PATCH") ∧
    (∀ (v : Bytes) (m : Nat), parseVersion v = .ok m ↔
      (v = b!"HTTP/1.0" ∧ m = 0) ∨
      (∃ d, isDigit d = true ∧ d ≠ 48 ∧ v = b!"HTTP/1." ++ [d] ∧ m = 1))

/--SECONDARY SPEC
**R43. A whole connection is answered as the proved functions decide, and is closed once,
last.** The server's connection code (`Shell.serveConn` and everything it calls: reading heads
and bodies, answering, files, the proxy, the relay, the access log) is generic over its effects;
the server runs it with the operating system's, and here it runs over a model in which the
client's bytes arrive in any pieces, every read may time out, see the peer close or fail, every
write may fail, every `stat` may answer anything (a stream of answers: the disk may change
between two questions), the clock may say anything and upstream connections may fail. In every
such world (`Sat`), and for every snapshot `S` of file and directory contents:
on a port without `ssl`, the connection never fails and what it does on the client's channel is a
`ConnTrace`: exchanges, each one reading exactly one request's wire (the bytes held before and the
bytes read are that request's `RequestWire` followed by what is held after, so pipelined requests
are answered one at a time, in order, RFC 9112 §9.3.2), answering it as `answerRequest` decides
(`Handled`: an in-memory answer is exactly `simpleWire` of it, `return 444` writes nothing, every
final head carries `Date`, `Server` and the server's `Connection` field, interim 1xx responses
never go to HTTP/1.0) with at most one upstream connection (`UpShape`); the connection goes on
only after a head that said `keep-alive`, which it says only when `keepalive_timeout` is not 0
and the request allows it (so after `Connection: close`, or an answer that says it, no further
request is read); it ends with exactly one close. A `100 Continue` is sent only for an HTTP/1.1
head that asked for one. On an `ssl` port the same holds on the TLS channel, with nothing on the
plain socket; a client speaking plain HTTP gets nginx's 400 page and the close; a failed
handshake is closed. Every `ConnTrace` is events that neither close the connection nor read
anything but data, then at most one read that did not return data (a timeout, the peer closing,
an error), then the close: nothing happens after the close, and a timeout closes at once.
Trusted (the effects' IO side, `Main.lean`): that `ioOps` and the links do what the model's
effects do: `recv` returns the next bytes, a timeout, the peer's close or an error; `send` writes
the bytes (or fails); `close` closes (TLS: LeanTLS's `close_notify` first); `stat`, `openFile`,
`readWhole`, `listDir` answer from the file system (`Main.statPath`); the clocks; `connect`.
Source: RFC 9112 §6.3, §9.3, §9.3.2, §9.6; RFC 9110 §6.6.1, §10.1.1, §15.2.
-/
def R43_whole_connection : Prop :=
  ∀ (S : Snap) (cx : Shell.Ctx),
    Sat (Shell.serveConn (mops S) cx false clientLink mAccept)
      (fun r es => r = .ok () ∧ ConnTrace cx .client b!"http" none [] es) ∧
    Sat (Shell.serveConn (mops S) cx true clientLink mAccept)
      (fun r es => r = .ok () ∧
        ((∃ sni, ConnTrace cx .tls b!"https" sni [] es) ∨
         (∃ b, es = [.send .client b, .close .client] ∧ PlainOnTls cx b) ∨
         es = [.close .client])) ∧
    (∀ ch sc sni p es, ConnTrace cx ch sc sni p es →
      ∃ es' L, es = es' ++ L ++ [.close ch] ∧ Clean ch es' ∧
        (L = [] ∨ ∃ x, L = [.recv ch x] ∧ ∀ d, x ≠ .data d)) ∧
    (∀ q : Request, q.wants100Continue = true → q.minor = 1)

/--SECONDARY SPEC
**R63. `100 Continue` is sent without waiting for the content.** In every exchange of a
connection (R43), the reads before the `100 Continue` were all made while the request head was
still incomplete (before each of them `connStep` said `readHead`): once the head is complete the
server reads nothing before it sends the `100 Continue` (for a request that asked, HTTP/1.1 with
`Expect: 100-continue`) or answers; only then are the content's bytes read. The same holds when a
connection ends while the content is read. The proxy does the same as an origin server: it answers
the expectation itself and does not forward `Expect` (R31).
Source: RFC 9110 §10.1.1.
-/
def R63_continue_first : Prop :=
    ∀ (cx : Shell.Ctx) (ch : Chan) (sc : Bytes) (sni : Option Bytes) (pend pend' : Bytes)
      (keep : Bool) (E : List Ev), Exchange cx ch sc sni pend pend' keep E →
      ∃ R1 C R2 A, E = R1 ++ C ++ R2 ++ A ∧
        (∀ e ∈ R1, ∃ d, e = .recv ch (.data d)) ∧ (∀ e ∈ R2, ∃ d, e = .recv ch (.data d)) ∧
        (C = [] ∨ C = [continueEv ch]) ∧
        ∀ j, j < R1.length → ∀ b : ByteArray, b.data.toList = pend ++ rxData ch (R1.take j) →
          ∃ k, connStep b 0 (bodyLimit cx.http) = .readHead k

/--SECONDARY SPEC
**R77. Each decided answer is sent by the function the specs are about.** For every effect
monad (the server's own `IO` one and the model of R43–R45 alike), every connection context,
request and body, the shell's `sendAnswer` sends the answer `answerRequest` decided (R43) as
follows: a file answer by `sendFile` (which sends its bytes with `sendFileRange`, R44) with
exactly the decided path, size, modification time, settings and error status; a directory
listing of exactly the decided directory, rendered by `autoindexPage` (R23); and a proxied
request by `proxyRequest` (R45) with exactly the decided upstream, target, method and header
changes, with the request's body only when it is to be forwarded. So the guarantees about which
file is served, which folder is listed and where a request is forwarded (R7, R11, R14, R17, R39)
reach what the connection sends: a shell that sent another file, listed another folder or
forwarded elsewhere would not satisfy this.
Source: nginx `root`, `alias`, `autoindex`, `proxy_pass`; CWE-22, CWE-284.
-/
def R77_dispatch : Prop :=
    ∀ {m : Type → Type} [Monad m] [MonadExcept IO.Error m] (o : Shell.Ops m) (cx : Shell.Ctx)
      (c : Shell.Link m) (req : Request) (body : ByteArray),
      (∀ path size mtime eff err,
        Shell.sendAnswer o cx c req body (.file path size mtime eff err) =
          Shell.sendFile o cx c req path size mtime eff err) ∧
      (∀ dir uri code ex,
        Shell.sendAnswer o cx c req body (.listing dir uri code ex) = (do
          let es ← o.listDir dir
          Shell.sendSimple o cx c (req.method == b!"HEAD")
            (keepAfter cx.http.keepaliveTimeout req code true) code b!"text/html"
            (autoindexPage uri es) ex)) ∧
      (∀ up target method fwd adds sets pv,
        Shell.sendAnswer o cx c req body (.proxy up target method fwd adds sets pv) =
          Shell.proxyRequest o cx c req (if fwd then body else .empty) up target method adds sets pv)

end LeanNginxSpec
