import LeanNginxSpec.Vocabulary
/-!
# Secondary specs: ReverseProxy

The requirements these primary specs are made of, each stated in full as a `def … : Prop`
with its requirement text (sentence, details, source). The statements are those of
`SRC/LEAN/PROOFS/LeanNginx/Requirements.lean`; the proof of each spec, under the same name in
`SRC/LEAN/PROOFS/LeanNginxProofs/SECONDARY_SPECS/ReverseProxy.lean`, is that theorem, so Lean checks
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
**R17. The upstream gets the path that was routed, and nothing it could misread.** With
`proxy_pass` without a URI part, the upstream's target is the routed path (decoded once,
normalised) re-encoded so that only unreserved bytes, `/` and `%XX` remain, followed by the query;
decoding it gives back exactly the routed path, and no segment is one that some servers read as
`..` (`..;`, a backslash). For both `proxy_pass` forms, the whole target is made of request-target
bytes whenever the query is (R2, R13), so it has no CR, LF, space or NUL: no request splitting
towards the upstream.
Source: nginx `proxy_pass`; CWE-436 (path confusion), CWE-93.
-/
def R17_proxy_target : Prop :=
  ∀ (h : HttpConf) (sv : Server) (req : Request) (v : Vars) (np : NPath) (o : Bytes → Option Kind)
     (up : Upstream) (target : Bytes) (hr : (route h sv req v np).run o = .proxy up target),
    (up.uri = none → ∃ p, target = withQuery p req.query ∧ percentDecode p = some np.uri ∧
      (∀ c ∈ p, proxySafeByte c = true ∨ c = 37) ∧ (∀ s ∈ np.segs, proxyAmbiguous s = false)) ∧
    ((∀ q, req.query = some q → ∀ c ∈ q, targetByteOk c = true) →
      ∀ c ∈ target, targetByteOk c = true)

/--SECONDARY SPEC
**R31. Proxy heads are unambiguous in both directions.** Towards the upstream: exactly one
`Host` (the configured upstream's); exactly one `Content-Length`, equal to the forwarded body's
length, when there is a body or the method is POST/PUT/PATCH, and none otherwise; no hop-by-hop
field and none the client names in `Connection`; one line per field, so no request splitting.
Back towards the client: no hop-by-hop, framing or proxy-set field of the upstream and none it
names in `Connection`; a `Content-Length` exactly when the upstream body's length is known, and
then exactly one, with that length; no `Transfer-Encoding` among `clientFields` (`add_header` can
add neither; the shell adds `Transfer-Encoding: chunked` only through `relayFields` when it
re-chunks a body of unknown length for an HTTP/1.1 client, R48). The
upstream's framing is accepted only when it is unambiguous (else 502); an interim 1xx answer is
never taken as the final one (`upstreamVerdict` gives a final answer only for 200–599; R35 says
how interim answers are relayed). The request the shell actually sends is `proxyHead` of
`proxyPlan`'s fields: `upstreamFields` plus `proxy_set_header`, `Max-Forwards` and `Via`, for
which R36 restates the `Host`, `Content-Length`, hop-by-hop and line-count promises (`Host` may
then be the configured `proxy_set_header Host` value); R45 proves that it is these bytes the shell
writes. The relay of the upstream body is `RelaySt.feed` (R42c), and R45 proves that the bytes
the shell writes to the client are exactly `RelaySt.run` of the bytes read. (Three earlier
conjuncts, about `upstreamHead`, `Dechunk` and `relayCounted`, which the server no longer calls,
were removed; their theorems stay in the specification.)
Source: RFC 9110 §7.6.1, §8.6, §15.2; RFC 9112 §6.3, §7.1; CWE-444, CWE-113.
-/
def R31_proxy_heads : Prop :=
    (∀ host m hs n, (upstreamFields host m hs n).filter (fun f => wireName f.1 == b!"host") =
      [(b!"Host", host)]) ∧
    (∀ host m hs n,
      (upstreamFields host m hs n).filter (fun f => wireName f.1 == b!"content-length") =
        if n > 0 || needsLength m then [(b!"Content-Length", decDigits n)] else []) ∧
    (∀ hs, ∀ f ∈ forwardable hs, f ∈ hs ∧ wireName f.1 ∉ hopByHop ∧ wireName f.1 ∉ connTokens hs) ∧
    (∀ hs, ∀ f ∈ relayable hs,
      f ∈ hs ∧ wireName f.1 ∉ hiddenUpstream ∧ wireName f.1 ∉ connTokens hs) ∧
    (∀ tokens date code hs fr adds keep,
      (clientFields (baseHeaders tokens date) code hs fr adds keep).filter
          (fun f => wireName f.1 == b!"content-length") =
        (match fr with | .length n => [(b!"Content-Length", decDigits n)] | _ => []) ∧
      (clientFields (baseHeaders tokens date) code hs fr adds keep).filter
          (fun f => wireName f.1 == b!"transfer-encoding") = []) ∧
    (∀ code hs fr, upstreamFraming code hs = some fr →
      (fr = .none ↔ bodyless code = true) ∧
      (∀ n, fr = .length n → headerVals hs b!"transfer-encoding" = [] ∧
        headerVals hs b!"content-length" ≠ [] ∧
        ∀ v ∈ headerVals hs b!"content-length", parseNat? v = some n) ∧
      (fr = .chunked → headerVals hs b!"content-length" = [] ∧
        (headerVals hs b!"transfer-encoding").map (fun v => lowerB (trimWS v)) = [b!"chunked"]) ∧
      (fr = .close →
        headerVals hs b!"content-length" = [] ∧ headerVals hs b!"transfer-encoding" = [])) ∧
    (∀ head code hs fr, upstreamVerdict head = .final code hs fr →
      200 ≤ code ∧ code ≤ 599 ∧ upstreamFraming code hs = some fr ∧
        ∃ fs, parseUpstreamHead head = some (code, fs) ∧ fs = hs)

/--SECONDARY SPEC
**R35. The proxy does not forward to itself, announces itself, and keeps the hop rules.**
Plain words: a `proxy_pass` that points back at its own server would forward each request to
itself until connections run out. `nginx -t` refuses one that names, with the same port, one of
the server's own listen addresses, or a loopback/"any" address (127.0.0.0/8, `::1`, `localhost`,
`0.0.0.0`, `::`) when the server listens on every address (`proxyHitsListen`). Names that only
resolve to this machine at run time are caught at run time instead: every request sent upstream
carries this server's `Via` entry `viaValue minor pseudo` (`1.<minor> <pseudonym>`, the protocol
the request came in with and a pseudonym chosen at random when the server starts), after the
client's own `Via` fields; a request whose `Via` already names the pseudonym (`viaHas`) is not
forwarded (`proxyPlan` answers `loop`, sent as 508 Loop Detected), and the entry this server
adds is one that check recognises, so a loop stops at its second pass. `Via` is not added to
responses: a reverse proxy is a gateway, which MAY send it there (nginx does not). An `OPTIONS`
with `Max-Forwards: 0` is answered here (`options`, a 200), with `n+1` it is forwarded with
exactly one `Max-Forwards: n`, with an invalid or repeated value it is refused (400); other
methods are never answered or refused for it. `TRACE` is never proxied (routing answers 405, as
nginx does), so the `Max-Forwards` rule for TRACE holds vacuously. An interim (1xx) upstream
answer is never taken as the final one: it is a 1xx other than 101 (an upstream 101 is a 502),
relayed to an HTTP/1.1 client as its status line and relayable fields (`interimWire`), and not
at all to an HTTP/1.0 client.
Not covered: the pseudonym's randomness and that every worker process uses the same one (the
shell does both); a loop through another proxy that strips `Via`.
Vocabulary: `proxyPlan pseudo minor method host hs bodyLen look sets` – the proxy's decision for a
request received over HTTP/1.`minor` with fields `hs`, sent upstream as `method` with default
`Host` `host`, `proxy_set_header` entries `sets` and variables `look`; `maxForwards hs` – the
parsed `Max-Forwards` (`absent`, `bad`, `val n`); `selfProxy`/`proxyHitsListen` – a location's
upstream reaching one of its server's listeners; `interimWire minor code hs` – what the client
gets for an interim answer.
Source: RFC 9110 §7.6, §7.6.2, §7.6.3, §9.3.8, §15.2; nginx (TRACE is 405).
-/
def R35_proxy_manners : Prop :=
    (∀ ds cfg w, elabConfig ds = .ok (cfg, w) →
      ∀ sv ∈ cfg.http.servers, ∀ l ∈ sv.locations, ∀ up, l.proxy = some up →
        ∀ li ∈ sv.listens, proxyHitsListen up li = false) ∧
    (∀ pseudo minor method host hs bodyLen look sets, viaHas pseudo hs = true →
      proxyPlan pseudo minor method host hs bodyLen look sets = .loop) ∧
    (∀ pseudo minor method host hs bodyLen look sets fs,
      proxyPlan pseudo minor method host hs bodyLen look sets = .forward fs →
      viaHas pseudo hs = false ∧
      fs.filter (fun f => wireName f.1 == b!"via") =
        (forwardable hs).filter (fun f => wireName f.1 == b!"via") ++
          [(b!"Via", viaValue minor pseudo)]) ∧
    (∀ pseudo minor (hs : List (Bytes × Bytes)) n, isToken pseudo = true →
      wireName n = b!"via" → (n, viaValue minor pseudo) ∈ hs → viaHas pseudo hs = true) ∧
    (∀ pseudo minor host hs bodyLen look sets, viaHas pseudo hs = false →
      (maxForwards hs = .val 0 →
        proxyPlan pseudo minor b!"OPTIONS" host hs bodyLen look sets = .options) ∧
      (maxForwards hs = .bad →
        proxyPlan pseudo minor b!"OPTIONS" host hs bodyLen look sets = .badMaxForwards) ∧
      (∀ n, maxForwards hs = .val (n + 1) →
        ∃ fs, proxyPlan pseudo minor b!"OPTIONS" host hs bodyLen look sets = .forward fs ∧
          fs.filter (fun f => wireName f.1 == b!"max-forwards") =
            [(b!"Max-Forwards", decDigits n)])) ∧
    (∀ pseudo minor method host hs bodyLen look sets, method ≠ b!"OPTIONS" →
      proxyPlan pseudo minor method host hs bodyLen look sets = .loop ∨
        ∃ fs, proxyPlan pseudo minor method host hs bodyLen look sets = .forward fs) ∧
    (∀ h sv req v np o up target, (route h sv req v np).run o = .proxy up target →
      req.method ≠ b!"TRACE") ∧
    (∀ head code hs, upstreamVerdict head = .interim code hs →
      100 ≤ code ∧ code < 200 ∧ code ≠ 101 ∧ parseUpstreamHead head = some (code, hs)) ∧
    (∀ minor code hs, interimWire 0 code hs = [] ∧
      (minor ≠ 0 → interimWire minor code hs = renderHead code (relayable hs) ∧
        ∀ f ∈ relayable hs,
          wireName f.1 ≠ b!"content-length" ∧ wireName f.1 ≠ b!"transfer-encoding"))

/--SECONDARY SPEC
**R36. `proxy_set_header` removes or replaces exactly the fields it names, and the upstream
head stays unambiguous.** Plain words: the effective `proxy_set_header` entries of a location
(inherited as a whole from the nearest block that has any, as in nginx) are expanded with the
request's variables (`setValue look sets n` is the expanded value for field `n`, `look` the
variables: `$remote_addr`, `$host`, `$proxy_add_x_forwarded_for`, `$http_<name>`, …). For every
configuration, request and set of entries, when the request is forwarded: (a) a field set to an
empty value is absent from the upstream request, whatever the client sent
(`proxy_set_header Authorization "";` guarantees the client's credentials never reach the
upstream); (b) a field set to a non-empty value appears exactly once, with the expanded value,
replacing the client's; `Host` appears exactly once, the set value if it expands to a valid
authority (`hostOk`: reg-name or `[IPv6]`, optional port, RFC 9112 §3.2; the rule applied to
clients' `Host`), else the configured upstream's; (c) no field the proxy owns can be set (`proxySetRefused`:
`Content-Length`, `Transfer-Encoding`, `Connection`, `Upgrade`, `Keep-Alive`, `TE`, `Trailer`,
`Proxy-Connection`, `Expect`, `Via`, `Max-Forwards`; `nginx -t` refuses them too), so R31's
promises still hold: exactly one `Content-Length` as the body requires, no hop-by-hop field but
the proxy's own `Host`, `Connection: close` and `Content-Length`, and one line per field, so no
expanded value can split the request (values are cleaned by `renderField`, R18).
Not covered: that each variable expands to what nginx would put there beyond the vectors
(`vector_proxy_plan`); `$remote_addr` comes from the shell.
Source: nginx `proxy_set_header`; RFC 9110 §7.6.1; CWE-113, CWE-444.
-/
def R36_proxy_set_header : Prop :=
    (∀ pseudo minor method host hs bodyLen look sets fs n,
      proxyPlan pseudo minor method host hs bodyLen look sets = .forward fs →
      n ≠ b!"host" →
      (setValue look sets n = some [] → fs.filter (fun f => wireName f.1 == n) = []) ∧
      (∀ v, v ≠ [] → setValue look sets n = some v →
        ∃ name, wireName name = n ∧ fs.filter (fun f => wireName f.1 == n) = [(name, v)])) ∧
    (∀ look sets n v, setValue look sets n = some v → n ∉ proxySetRefused) ∧
    (∀ pseudo minor method host hs bodyLen look sets fs,
      proxyPlan pseudo minor method host hs bodyLen look sets = .forward fs →
      fs.filter (fun f => wireName f.1 == b!"host") =
        [(b!"Host", match setValue look sets b!"host" with
          | some v => if hostOk v then v else host
          | none => host)] ∧
      fs.filter (fun f => wireName f.1 == b!"content-length") =
        (if bodyLen > 0 || needsLength method then [(b!"Content-Length", decDigits bodyLen)] else []) ∧
      (∀ f ∈ fs, wireName f.1 ∈ hopByHop →
        f.1 = b!"Host" ∨ f = (b!"Connection", b!"close") ∨
          f = (b!"Content-Length", decDigits bodyLen))) ∧
    (∀ m t fs, (∀ c ∈ m ++ t, c ≠ 10) → (proxyHead m t fs).count 10 = fs.length + 2)

/--SECONDARY SPEC
**R40d. The proxy forwards and relays fields unchanged, and speaks HTTP/1.1 in origin form.**
Towards the upstream, about what the shell sends (`proxyHead method target fs`, then the body,
for `proxyPlan … = .forward fs`; `Main.proxyRequest`): the request line is
`method SP target SP HTTP/1.1` (RFC 9112 §2.3: its own version) and is followed directly by
`Host`, the only `Host` line; exactly
one `Connection: close`; exactly one `Content-Length`, equal to the body's length, when there is
a body or the method is POST/PUT/PATCH (none otherwise), and no `Transfer-Encoding`; every client
field that is not hop-by-hop, not named in the client's `Connection`, not named by a
`proxy_set_header` entry (the RFC's "unless configured"; `setValue look sets x = none`), not
`Via` (the proxy appends its own entry after the client's, R35) and not `Max-Forwards` on an
`OPTIONS` (decremented, R35) — so unrecognized fields, `Authorization` and the conditional
fields — is forwarded with the same lines, values and order; the target starts with `/` (origin
form, also across internal redirects and `error_page`), given a `proxy_pass` URI part that
starts with `/`, as every parsed one does. Back towards the client: every upstream field the
proxy does not hide and that the upstream does not name in `Connection` (`Allow`,
`WWW-Authenticate`, `Vary`, …) is relayed with the same lines in the same order, followed only by
the location's `add_header` lines of that name (none for statuses `add_header` does not apply to,
such as 401 and 405); the proxy's own fields (`Server`, `Date`, `Content-Length`, `Connection`)
never repeat a relayed one, and there is exactly one `Date`, the proxy's, unless `add_header`
adds one.
That the shell writes `proxyHead` of `proxyPlan`'s fields and the body unchanged, once, and never
retries is R45 (over the model); the `Date` value is the shell's clock (trusted).
Source: RFC 9110 §5.1, §5.3, §6.2, §6.6.1, §7.1, §7.6.1, §8.6, §10.2.1, §11.6.1, §11.6.2,
§12.5.5, §13.2.1; RFC 9112 §2.2, §3.2, §3.2.1, §6.1, §9.3.
-/
def R40d_proxy_fields : Prop :=
    (∀ m t fs, proxyHead m t fs =
      m ++ [32] ++ t ++ b!" HTTP/1.1" ++ [13, 10] ++ fs.flatMap renderField ++ [13, 10]) ∧
    (∀ pseudo minor m host hs n look sets fs t,
      proxyPlan pseudo minor m host hs n look sets = .forward fs →
      (∃ rest, proxyHead m t fs = upstreamLine m t ++ b!"Host: " ++ rest) ∧
      (fs.filter (fun f => wireName f.1 == b!"host")).length = 1 ∧
      fs.filter (fun f => wireName f.1 == b!"connection") = [(b!"Connection", b!"close")] ∧
      fs.filter (fun f => wireName f.1 == b!"content-length") =
        (if n > 0 || needsLength m then [(b!"Content-Length", decDigits n)] else []) ∧
      fs.filter (fun f => wireName f.1 == b!"transfer-encoding") = [] ∧
      ∀ x, x ∉ hopByHop → x ∉ connTokens hs → setValue look sets x = none → x ≠ b!"via" →
        (x ≠ b!"max-forwards" ∨ m ≠ b!"OPTIONS") →
        fs.filter (fun f => wireName f.1 == x) = hs.filter (fun f => wireName f.1 == x)) ∧
    (∀ h port req vars users o up t m fwd adds sets pv,
      (serveRequest h port req vars users).run o = .proxy up t m fwd adds sets pv →
      (∀ u, up.uri = some u → u.head? = some 47) → t.head? = some 47) ∧
    (∀ s up, parseUpstream s = .ok up → ∀ u, up.uri = some u → u.head? = some 47) ∧
    (∀ tokens date code hs fr adds keep x, x ∉ hiddenUpstream → x ∉ connTokens hs →
      (clientFields (baseHeaders tokens date) code hs fr adds keep).filter
          (fun f => wireName f.1 == x) =
        hs.filter (fun f => wireName f.1 == x) ++
          (addFor adds code).filter (fun f => wireName f.1 == x) ∧
      (code ∉ addHeaderCodes →
        (clientFields (baseHeaders tokens date) code hs fr adds keep).filter
          (fun f => wireName f.1 == x) = hs.filter (fun f => wireName f.1 == x))) ∧
    (∀ hs, ∀ f ∈ relayable hs,
      wireName f.1 ∉ [b!"server", b!"date", b!"content-length", b!"connection"]) ∧
    (∀ tokens date code hs fr (adds : List (Bytes × Bytes)) keep,
      (∀ e ∈ adds, wireName e.1 ≠ b!"date") →
      (clientFields (baseHeaders tokens date) code hs fr adds keep).filter
        (fun f => wireName f.1 == b!"date") = [(b!"Date", date)])

/--SECONDARY SPEC
**R42c. A proxied response cannot desynchronise the client connection.** The upstream's
response head ends at its first empty line (`upHeadStep`, the same search as for requests;
scanning only new bytes finds the same end): the bytes read are the head, the empty line, and the
rest, where the body starts. Its body is relayed by `RelaySt.feed` (`Main.relayLoop` only moves
the bytes, `RelaySt.run` over the pieces read): a body of known length sends exactly its first `n`
bytes, whatever reads they arrive in, and is complete exactly when all `n` came; a chunked body is
decoded by the strict decoder of request bodies (R34), so it finishes only on a well-formed
encoding and then the client got exactly its data, and every well-formed encoding finishes,
whatever follows it (nothing after its last chunk is sent); a close-delimited body sends
everything and is never complete. The client connection is kept only when the response's head
said where its body ends and the body sent ends there: no body was sent and none was announced
(204/304/1xx framing, or HEAD), or the head said `Content-Length: n` (R31) and exactly `n` bytes were
sent. A short, malformed, chunked or close-delimited relay closes the client connection, so no
upstream bytes are ever read by the client as the start of the next response.
That the shell's relay (`Shell.relayLoop`) sends what `RelaySt.feed` says and stops when the state
is not `waiting`, and relays every interim head before the final one, is R45 (over the model).
Source: RFC 9112 §6.3, §7.1; CWE-444.
-/
def R42c_proxy_relay : Prop :=
    (∀ buf k h rest, upHeadStep buf k = .head h rest →
      ∃ sep, buf.data.toList = h.data.toList ++ sep ++ rest.data.toList ∧
        (sep = [10, 10] ∨ sep = [10, 13, 10]) ∧ h.size ≤ maxHead ∧
        ∀ j, k ≤ j → j < h.size → headEndAt buf j = none) ∧
    (∀ buf d k, (∀ j, j < k → headEndAt buf j = none) →
      upHeadStep buf k = upHeadStep buf 0 ∧
      (∀ k', upHeadStep buf k = .more k' → ∀ j, j < k' → headEndAt (buf ++ d) j = none)) ∧
    (∀ ps n, 0 < n →
      (RelaySt.run (.counted n) ps).2 = (ps.flatMap (·.data.toList)).take n ∧
      ((RelaySt.run (.counted n) ps).1 = .finished ↔ n ≤ (ps.flatMap (·.data.toList)).length)) ∧
    (∀ ps sent, RelaySt.run (.chunks .start) ps = (.finished, sent) →
      ∃ cs zs x tr rest, chunkedOk cs zs x tr = true ∧
        ps.flatMap (·.data.toList) = chunkedWire cs zs x tr ++ rest ∧ sent = cs.flatMap Chunk.data) ∧
    (∀ ps cs zs x tr rest, chunkedOk cs zs x tr = true →
      ps.flatMap (·.data.toList) = chunkedWire cs zs x tr ++ rest →
      RelaySt.run (.chunks .start) ps = (.finished, cs.flatMap Chunk.data)) ∧
    (∀ ps, RelaySt.run .toClose ps = (.toClose, ps.flatMap (·.data.toList)) ∧
      RelaySt.run .finished ps = (.finished, [])) ∧
    (∀ head fr ps ka req code,
      keepAfter ka req code
        (fr.delimited && (RelaySt.run (RelaySt.start (relayMode head fr)) ps).1.complete) = true →
      ((fr = .none ∨ head = true) ∧ (RelaySt.run (RelaySt.start (relayMode head fr)) ps).2 = []) ∨
      (∃ n, fr = .length n ∧ head = false ∧
        (RelaySt.run (RelaySt.start (relayMode head fr)) ps).2 = (ps.flatMap (·.data.toList)).take n ∧
        (RelaySt.run (RelaySt.start (relayMode head fr)) ps).2.length = n))

/--SECONDARY SPEC
**R45. The proxy writes what `proxyPlan` decides, once, and relays what `RelaySt` decides.**
For a proxied request (`proxyRequest`, over the model): the client gets one `Answered` response;
upstream there is nothing (a loop, a bad `Max-Forwards`, `OPTIONS` answered here), or exactly one
connection attempt: it failed (and the client got 502), or the request — `proxyHead` of the fields
`proxyPlan` chose, then the body — was written once, first, and the connection was closed last,
with only reads in between. No request is retried (RFC 9110 §9.2.2), and every upstream request
says `Connection: close` (R40d) and is the only one on its connection, which is closed after the
response (RFC 9112 §9.6). Once connected (`proxyOn`): the client gets the upstream's interim heads
(only on HTTP/1.1), then either nginx's 502/504 page after the upstream connection was closed (the
upstream failed, timed out, or sent an invalid or ambiguous head: no response of the upstream is
relayed, RFC 9112 §6.3), or one head built by `relayFields` from a final `upstreamVerdict` of
the bytes read, followed by exactly `relayRunE` of the bytes after that head, the pieces read and
the upstream's close if one was read: the content is relayed unchanged (only a chunked transfer
coding is removed, RFC 9110 §7.7), and when the client gets it re-chunked (`chunkOut`: HTTP/1.1,
not HEAD, an upstream body that is chunked or ends at the close; R48) every piece is one chunk and
the last chunk is written only in the step in which the upstream body became complete. The client
connection is kept only if the relay ended complete (`finished`) and the head said where the body
ends (R42c, RFC 9112 §6.3, §8).
Trusted: the effects, as in R43 (`connect` resolves and connects; IPv4 first).
Source: RFC 9110 §7.7, §9.2.2, §15.2, §15.5.20; RFC 9112 §6.3, §7.1, §8, §9.6.
-/
def R45_proxy_exchange : Prop :=
  ∀ (S : Snap) (cx : Shell.Ctx) (ch : Chan) (hc : ∀ i, ch ≠ .up i) (sc : Bytes)
     (sni : Option Bytes),
    (∀ req body up target method adds sets vars,
      Sat (Shell.proxyRequest (mops S) cx (mLink ch sc sni) req body up target method adds sets vars)
        (ProxyTrace ch req.minor (cx.http.keepaliveTimeout != 0 && req.keepAlive)
          (proxyPlan cx.via req.minor method (upstreamHost up) req.headers body.size
            (proxyLookup req.headers vars up) sets) up
          (fun fields => reqBytes method target fields body))) ∧
    (∀ i req body up target method fields adds,
      Sat (Shell.proxyOn (mops S) cx (mLink ch sc sni) (mLink (.up i) b!"http" none) req body up
          target method fields adds)
        (ProxyOnTrace ch i (reqBytes method target fields body) (req.method == b!"HEAD") adds
          req.minor (cx.http.keepaliveTimeout != 0 && req.keepAlive)))

/--SECONDARY SPEC
**R48. The proxy speaks HTTP/1.1 upstream and never passes off a cut-short body as complete.**
The upstream request line carries HTTP/1.1, the proxy's own version (R40d). An upstream body whose
length is not known in advance (chunked or ending at the close) is re-chunked for an HTTP/1.1
client (`chunkOut`: not for HEAD, not for HTTP/1.0, which gets it delimited by the close); the
last chunk is sent only in the step in which the upstream body became complete, so a counted or
chunked upstream body cut short by the upstream's close leaves the client without a last chunk
(the connection is then closed): the answer is marked incomplete, as nginx does (RFC 9112 §8).
Data re-chunked this way is a chunked body the strict decoder of R34 reads back (vector). That
the shell sends exactly these bytes, one write per piece, and keeps the connection only after a
complete relay, is R45 (`relayRunE`, over the model).
Source: RFC 9112 §2.3, §6.3, §7.1, §8; nginx `proxy_http_version`, `chunked_transfer_encoding`.
-/
def R48_proxy_http11 : Prop :=
    (∀ m t host hs n, upstreamHead m t host hs n =
      m ++ [32] ++ t ++ b!" HTTP/1.1" ++ [13, 10] ++
        (upstreamFields host m hs n).flatMap renderField ++ [13, 10]) ∧
    (∀ minor head fr, chunkOut minor head fr = true ↔
      minor ≠ 0 ∧ head = false ∧ (fr = .chunked ∨ fr = .close)) ∧
    (∀ (st : RelaySt) (d : ByteArray),
      ((st.feedChunked d).1.complete = false →
        (st.feedChunked d).2 = chunkWire ((st.feed d).2.bytes d)) ∧
      ((st.eofChunked).2 ≠ [] → st.close.complete = true ∧ (st.eofChunked).2 = lastChunk)) ∧
    (RelaySt.counted 5).eofChunked = (.broken, []) ∧
    (RelaySt.chunks .start).eofChunked = (.broken, []) ∧
    chunkFeed 100 .start 0 (chunkWire b!"hello" ++ chunkWire [] ++ chunkWire b!", world" ++ lastChunk) =
      (.done 27, b!"hello, world")

/--SECONDARY SPEC
**R53. `proxy_pass` with a URI part cannot be walked out of it.** For every configuration and
request that routing forwards to an upstream with a URI part `u` (`proxy_pass http://h/u…`), the
upstream target is `p` (then the query), where `p` starts with `u` as configured (percent-encoded)
and has no segment that some servers read as `.` or `..` (`.`, `..`, `..;x`, a backslash), neither
as sent nor once percent-decoded. With `location /public { proxy_pass http://up/public/; }`,
`GET /public../admin/secret` is refused (400) instead of reaching `/admin/secret`; nginx 1.30.9
forwards `/public/../admin/secret`.
Source: nginx `proxy_pass`; CWE-22, CWE-436.
-/
def R53_proxy_uri_confined : Prop :=
  ∀ (h : HttpConf) (sv : Server) (req : Request) (v : Vars) (np : NPath) (o : Bytes → Option Kind)
     (up : Upstream) (target u : Bytes) (hr : (route h sv req v np).run o = .proxy up target)
     (hu : up.uri = some u),
    ∃ p rest, target = withQuery p req.query ∧ p = percentEncode u ++ rest ∧
      (∀ s ∈ splitOnByte 47 p, proxyAmbiguous s = false) ∧
      ∃ d, percentDecode p = some d ∧ ∀ s ∈ splitOnByte 47 d, proxyAmbiguous s = false

/--SECONDARY SPEC
**R62. The proxy forwards conditional fields, and frames an upstream status by its class.**
Every `If-Match`, `If-None-Match`, `If-Modified-Since`, `If-Unmodified-Since` and `If-Range` field
of a proxied request is forwarded (unless the client named it in `Connection`, which makes it
hop-by-hop); the proxy itself evaluates none of them (R37: proxied answers are left alone). For
a final upstream status other than 204 and 304, the end of the body is found exactly as for the
`x00` status of its class (an unknown 1xx other than 101 is interim like 100, R35); the status
itself is relayed unchanged.
Source: RFC 9110 §7.6.1, §13.2.1, §15.
-/
def R62_proxy_conditionals_and_classes : Prop :=
    (∀ (hs : List (Bytes × Bytes)) (f : Bytes × Bytes), f ∈ hs →
      wireName f.1 ∈ [b!"if-match", b!"if-none-match", b!"if-modified-since", b!"if-unmodified-since",
        b!"if-range"] →
      wireName f.1 ∉ connTokens hs → f ∈ forwardable hs) ∧
    (∀ (code : Nat) (hs : List (Bytes × Bytes)), 200 ≤ code → code < 600 → code ≠ 204 → code ≠ 304 →
      upstreamFraming code hs = upstreamFraming (code / 100 * 100) hs)

/--SECONDARY SPEC
**R74. Every request target the server sends upstream is one it would read itself.** RFC 9110
§2.3: a recipient must be able to read protocol elements as long as those it generates. The
server reads request targets of at most `maxTarget` (8192) bytes (414 beyond). For every
configuration, request, file system and limiter state, a target `serveRequest` forwards to an
upstream is at most `maxTarget` bytes: strict percent-encoding of the routed path can make it
longer than the client's, and such a request is answered 414 instead of forwarded (nginx forwards
it). (Field lines the server writes read back at any length, R70.)
Source: RFC 9110 §2.3; RFC 9112 §3.
-/
def R74_proxy_target_len : Prop :=
    (∀ (h : HttpConf) (port : Nat) (req : Request) (vars : Server → Vars)
      (users : Bytes → List (Bytes × Bytes)) (o : Bytes → Option Kind) (up : Upstream) (t m : Bytes)
      (fb : Bool) (adds sets : List (Bytes × Bytes)) (vs : Vars),
      (serveRequest h port req vars users).run o = .proxy up t m fb adds sets vs →
      t.length ≤ maxTarget) ∧
    (∀ (head : Bytes) (r : Request), parseRequest head = .ok r → r.target.length ≤ maxTarget)

/--SECONDARY SPEC
**R75. The upstream `Host` is the configured upstream's or a valid authority.** RFC 9112
§3.2: the `Host` a client sends is the authority of the target URI. For every forwarded request,
the one `Host` field of the upstream request (R36) is the configured upstream's (`proxy_pass`
host and port, the authority of the URI the request goes to) or a `proxy_set_header Host` value
that is a valid authority (`hostOk`: a reg-name or bracketed IPv6 literal with an optional port,
the rule applied to clients' `Host`); a value that expands to anything else (empty, a wildcard
server name, a client's `Host` with a space) is replaced by the configured one.
Source: RFC 9112 §3.2; RFC 3986 §3.2; nginx `proxy_set_header`.
-/
def R75_upstream_host : Prop :=
    ∀ (pseudo : Bytes) (minor : Nat) (method host : Bytes) (hs : List (Bytes × Bytes))
      (bodyLen : Nat) (look : Bytes → Option Bytes) (sets fs : List (Bytes × Bytes)),
      proxyPlan pseudo minor method host hs bodyLen look sets = .forward fs →
      ∃ v, fs.filter (fun f => wireName f.1 == b!"host") = [(b!"Host", v)] ∧
        (v = host ∨ hostOk v = true)

end LeanNginxSpec
