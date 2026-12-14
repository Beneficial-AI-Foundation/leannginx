import LeanNginxSpec.Vocabulary
/-!
# Secondary specs: RequestParsing

The requirements these primary specs are made of, each stated in full as a `def … : Prop`
with its requirement text (sentence, details, source). The statements are those of
`SRC/LEAN/PROOFS/LeanNginx/Requirements.lean`; the proof of each spec, under the same name in
`SRC/LEAN/PROOFS/LeanNginxProofs/SECONDARY_SPECS/RequestParsing.lean`, is that theorem, so Lean checks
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
**R40a. Only origin-form and absolute-form (`http://`, `https://`) targets are accepted, and
an absolute URI must name a host.** Every accepted request's target starts with `/`, or is an
`http://` or `https://` URI (scheme in any letter case) whose authority is non-empty and shaped
like a host with an optional port, and that authority is the request's host (the `Host` field is
then ignored). Authority-form, asterisk-form and other schemes are never accepted. (An `https://`
target is accepted as RFC 9112 §3.2.2 requires; one received without TLS is answered 421, R38.)
An origin-form target may start with `//` (`GET //evil.com/x` is the path `/evil.com/x`, R3);
it never names a host, and R33 keeps it from becoming one in a `Location`.
Not covered: whether an absolute URI's authority names this server (it is routed by
`server_name` like a `Host`).
Source: RFC 9110 §4.2.1, §4.2.2, §7.1; RFC 9112 §3.2, §3.2.2.
-/
def R40a_request_targets : Prop :=
    ∀ (head : Bytes) (r : Request), parseRequest head = .ok r →
      r.target.head? = some 47 ∨
        (∃ n, ((n = 7 ∧ isPrefixB b!"http://" (lowerB r.target) = true) ∨
            (n = 8 ∧ isPrefixB b!"https://" (lowerB r.target) = true)) ∧
          (splitAuthority (r.target.drop n)).1 ≠ [] ∧
          hostOk (splitAuthority (r.target.drop n)).1 = true ∧
          r.host = some (hostName (splitAuthority (r.target.drop n)).1))

/--SECONDARY SPEC
**R40b. Received fields are parsed as RFC 9110 says.** A request head is never processed
beyond `maxHead` (32 KiB): the server stops waiting for a head once it holds more without one,
every head it parses ends within it, and the answer to a longer one is 414 when the request line
itself is too long, else 431 (`tooLargeCode`, R38). Every stored field
value, in a request or an upstream response, is trimmed of surrounding spaces and tabs. A list
value `e₁,…,eₙ` (`joinWith [44] es`) is read as exactly its elements with their OWS trimmed, and
replacing it by any list with the same non-blank elements in the same order (empty elements added
or removed anywhere) changes neither keep-alive (`Connection`) nor gzip (`Accept-Encoding`). An
upstream response head with a space or tab before a field's colon, or an obs-folded line, is
refused (502) instead of being forwarded.
Not covered: list fields other than `Connection` and `Accept-Encoding`.
Source: RFC 9110 §5.4, §5.5, §5.6.1.2; RFC 9112 §5.1, §5.2.
-/
def R40b_received_fields : Prop :=
    (∀ buf k mb,
      (∀ s, frame buf k mb = .needHead s → buf.size ≤ maxHead) ∧
      (∀ req hs he bs be, frame buf k mb = .ready req hs he bs be → he ≤ maxHead) ∧
      (∀ code hs he, frame buf k mb = .bad code hs he → he ≤ maxHead) ∧
      (∀ req hs he bs, frame buf k mb = .chunked req hs he bs → he ≤ maxHead) ∧
      (tooLargeCode buf = 414 ∨ tooLargeCode buf = 431)) ∧
    (∀ head r, parseRequest head = .ok r → ∀ f ∈ r.headers,
      (∀ c, f.2.head? = some c → isWS c = false) ∧ (∀ c, f.2.getLast? = some c → isWS c = false)) ∧
    (∀ head code hs, parseUpstreamHead head = some (code, hs) → ∀ f ∈ hs,
      (∀ c, f.2.head? = some c → isWS c = false) ∧ (∀ c, f.2.getLast? = some c → isWS c = false)) ∧
    (∀ es : List Bytes, es ≠ [] → (∀ e ∈ es, 44 ∉ e) →
      (splitOnByte 44 (joinWith [44] es)).map trimWS = es.map trimWS) ∧
    (∀ (r : Request) pre post n (es es' : List Bytes), es ≠ [] → es' ≠ [] →
      (∀ e ∈ es ++ es', 44 ∉ e) →
      es.filter (fun e => trimWS e != []) = es'.filter (fun e => trimWS e != []) →
      { r with headers := pre ++ (n, joinWith [44] es) :: post }.keepAlive =
        { r with headers := pre ++ (n, joinWith [44] es') :: post }.keepAlive ∧
      acceptsGzip (pre ++ (n, joinWith [44] es) :: post) =
        acceptsGzip (pre ++ (n, joinWith [44] es') :: post)) ∧
    (∀ head line rest, headLines head = line :: rest →
      (∃ l ∈ rest, (∃ c, l.head? = some c ∧ isWS c = true) ∨
        (∃ c, (splitFirst 58 l).1.getLast? = some c ∧ isWS c = true)) →
      upstreamVerdict head = .bad ∧ upstreamErrorCode .bad = 502)

/--SECONDARY SPEC
**R61. Fields the server does not act on are ignored.** For every field name `x` other than
`Authorization` and the four preconditions an in-memory answer evaluates, a request without its
`x` fields gets exactly the same answer (`answerRequest`, for the same variables); for every `x`
other than the preconditions, `If-Range`, `Range` and `Accept-Encoding`, a file's plan (status,
fields and bytes, `filePlan`) is the same too; keep-alive reads only `Connection` and
`100 Continue` only `Expect`. In particular `Upgrade` (in HTTP/1.0 or 1.1: the server never
switches protocols, and the proxy never forwards it), `Content-Range` in a request, and `If-Range`
for an answer that does not support ranges (in-memory answers, listings, errors) change nothing.
Not covered: a configuration can read any field itself (`$http_x` in `return`, `add_header`,
`proxy_set_header`); then that field matters because the operator asked for it.
Source: RFC 9110 §7.8, §13.1.5, §14.4.
-/
def R61_ignored_fields : Prop :=
    (∀ x : Bytes, x ∉ [b!"authorization", b!"if-match", b!"if-none-match", b!"if-modified-since",
        b!"if-unmodified-since"] →
      ∀ (h : HttpConf) (port : Nat) (tls : Bool) (sni : Option Bytes) (req : Request)
        (vars : Server → Vars) (users : Bytes → List (Bytes × Bytes)),
        answerRequest h port tls sni { req with headers := req.headers.filter (fun f => f.1 != x) }
          vars users = answerRequest h port tls sni req vars users) ∧
    (∀ x : Bytes, x ∉ [b!"if-match", b!"if-none-match", b!"if-modified-since", b!"if-unmodified-since",
        b!"if-range", b!"range", b!"accept-encoding"] →
      ∀ (types : List (Bytes × Bytes)) (req : Request) (path : Bytes) (size : Nat) (mtime now : Int)
        (eff : Settings) (err : Option (Nat × List (Bytes × Bytes))),
        filePlan types { req with headers := req.headers.filter (fun f => f.1 != x) } path size mtime
          now eff err = filePlan types req path size mtime now eff err) ∧
    (∀ (x : Bytes) (req : Request), b!"connection" ≠ x →
      ({ req with headers := req.headers.filter (fun f => f.1 != x) } : Request).keepAlive = req.keepAlive) ∧
    (∀ (x : Bytes) (req : Request), b!"expect" ≠ x →
      ({ req with headers := req.headers.filter (fun f => f.1 != x) } : Request).wants100Continue =
        req.wants100Continue) ∧
    (b!"upgrade" ∉ [b!"authorization", b!"if-match", b!"if-none-match", b!"if-modified-since",
        b!"if-unmodified-since"] ∧
      b!"upgrade" ∉ [b!"if-match", b!"if-none-match", b!"if-modified-since", b!"if-unmodified-since",
        b!"if-range", b!"range", b!"accept-encoding"] ∧
      b!"content-range" ∉ [b!"authorization", b!"if-match", b!"if-none-match", b!"if-modified-since",
        b!"if-unmodified-since"] ∧
      b!"content-range" ∉ [b!"if-match", b!"if-none-match", b!"if-modified-since",
        b!"if-unmodified-since", b!"if-range", b!"range", b!"accept-encoding"] ∧
      b!"if-range" ∉ [b!"authorization", b!"if-match", b!"if-none-match", b!"if-modified-since",
        b!"if-unmodified-since"]) ∧
    hopByHop.contains b!"upgrade" = true

end LeanNginxSpec
