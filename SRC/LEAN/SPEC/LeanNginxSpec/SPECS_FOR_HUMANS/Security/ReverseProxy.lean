import SPEC.LeanNginxSpec.Vocabulary

/-!
# Security: Reverse proxy

Reverse proxy: what goes to the upstream server, and what comes back from it, cannot be read two
ways.
-/

set_option linter.unusedVariables false

namespace LeanNginxSpec
open LeanNginx LeanNginx.Proofs

/--PRIMARY SPEC
When a request is passed to another (upstream) server with 'proxy_pass' without a path part, the
upstream receives exactly the routed path, re-encoded so that it contains only letters, digits, a
few safe symbols, '/' and '%' escapes, followed by the query; decoding it gives back the routed
path, and no part of it is one that some servers read as '..'. For both forms of proxy_pass, if the
query contains no control characters or spaces, neither does the whole address sent upstream.

**R17. The upstream gets the path that was routed, and nothing it could misread.** With
`proxy_pass` without a URI part, the upstream's target is the routed path (decoded once,
normalised) re-encoded so that only unreserved bytes, `/` and `%XX` remain, followed by the query;
decoding it gives back exactly the routed path, and no segment is one that some servers read as
`..` (`..;`, a backslash). For both `proxy_pass` forms, the whole target is made of request-target
bytes whenever the query is (R2, R13), so it has no CR, LF, space or NUL: no request splitting
towards the upstream.
Source: nginx `proxy_pass`; CWE-436 (path confusion), CWE-93. primary-spec -/
def R17_proxy_target : Prop :=
  ∀ (h : HttpConf) (sv : Server) (req : Request) (v : Vars) (np : NPath) (o : Bytes → Option Kind)
    (up : Upstream) (target : Bytes) (hr : (route h sv req v np).run o = .proxy up target),
    (up.uri = none → ∃ p, target = withQuery p req.query ∧ percentDecode p = some np.uri ∧
      (∀ c ∈ p, proxySafeByte c = true ∨ c = 37) ∧ (∀ s ∈ np.segs, proxyAmbiguous s = false)) ∧
    ((∀ q, req.query = some q → ∀ c ∈ q, targetByteOk c = true) →
      ∀ c ∈ target, targetByteOk c = true)

/--PRIMARY SPEC
Towards the upstream server: exactly one Host header (the configured upstream's), exactly one
Content-Length equal to the forwarded body's length when there is a body or the method is POST, PUT
or PATCH (none otherwise), no connection-specific header and none the client names in Connection,
and one line per header (when the method and address contain no line break). Back towards the
client: none of the upstream's connection-specific, hidden or Connection-named headers; a Content-
Length exactly when the upstream's body length is known, with that length; never Transfer-Encoding.
The upstream's answer is accepted only if its length is stated unambiguously and its status is 200
to 599; a chunked body is decoded exactly, and a body of known length is relayed exactly that many
bytes.

**R31. Proxy heads are unambiguous in both directions.** Towards the upstream: exactly one
`Host` (the configured upstream's); exactly one `Content-Length`, equal to the forwarded body's
length, when there is a body or the method is POST/PUT/PATCH, and none otherwise; no hop-by-hop
field and none the client names in `Connection`; one line per field, so no request splitting.
Back towards the client: no hop-by-hop, framing or proxy-set field of the upstream and none it
names in `Connection`; a `Content-Length` exactly when the upstream body's length is known, and
then exactly one, with that length; never `Transfer-Encoding` (`add_header` can add neither). The
upstream's framing is accepted only when it is unambiguous (else 502); interim 1xx answers are
never relayed; a chunked body is decoded exactly and nothing after its last chunk is relayed; a
body of known length relays exactly that many bytes, whatever reads they arrive in.
Source: RFC 9110 §7.6.1, §8.6, §15.2; RFC 9112 §6.3, §7.1; CWE-444, CWE-113. primary-spec -/
def R31_proxy_heads : Prop :=
    (∀ host m hs n, (upstreamFields host m hs n).filter (fun f => wireName f.1 == b!"host") =
      [(b!"Host", host)]) ∧
    (∀ host m hs n,
      (upstreamFields host m hs n).filter (fun f => wireName f.1 == b!"content-length") =
        if n > 0 || needsLength m then [(b!"Content-Length", decDigits n)] else []) ∧
    (∀ hs, ∀ f ∈ forwardable hs, f ∈ hs ∧ wireName f.1 ∉ hopByHop ∧ wireName f.1 ∉ connTokens hs) ∧
    (∀ m t host hs n, (∀ c ∈ m ++ t, c ≠ 10) →
      (upstreamHead m t host hs n).count 10 = (upstreamFields host m hs n).length + 2) ∧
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
        ∃ fs, parseUpstreamHead head = some (code, fs) ∧ fs = hs) ∧
    (∀ (cs : List (Bytes × Bytes)) (rest : Bytes), (∀ ch ∈ cs, GoodChunk ch) →
      Dechunk.start.feed (cs.flatMap (fun ch => encodeChunk ch.1 ch.2) ++ b!"0\r\n\r\n" ++ rest) =
        (.done, cs.flatMap (·.2))) ∧
    (∀ head n cs, relayMode head (.length n) = (if head then .nothing else .exactly n) ∧
      relayCounted n cs = cs.flatten.take n)

end LeanNginxSpec
