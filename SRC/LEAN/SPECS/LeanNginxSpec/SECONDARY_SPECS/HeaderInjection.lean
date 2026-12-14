import LeanNginxSpec.Vocabulary
/-!
# Secondary specs: HeaderInjection

The requirements these primary specs are made of, each stated in full as a `def … : Prop`
with its requirement text (sentence, details, source). The statements are those of
`SRC/LEAN/PROOFS/LeanNginx/Requirements.lean`; the proof of each spec, under the same name in
`SRC/LEAN/PROOFS/LeanNginxProofs/SECONDARY_SPECS/HeaderInjection.lean`, is that theorem, so Lean checks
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
**R2. What a client sends cannot start a new line anywhere.** Header values carry no NUL,
CR or LF; the host carries none of NUL, CR, LF, space, `/`, `"`, `<`; the query is made of
request-target bytes. So a value copied into a response header, a log line, a redirect or an
upstream request cannot inject a header or a request (CWE-113, CWE-93).
Source: RFC 9110 §5.5, RFC 9112 §3.2.
-/
def R2_request_values_inert : Prop :=
  ∀ (head : Bytes) (r : Request) (h : parseRequest head = .ok r),
    (∀ f ∈ r.headers, ∀ c ∈ f.2, c ≠ 0 ∧ c ≠ 10 ∧ c ≠ 13) ∧
    (∀ host, r.host = some host →
      ∀ c ∈ host, c ≠ 0 ∧ c ≠ 10 ∧ c ≠ 13 ∧ c ≠ 32 ∧ c ≠ 47 ∧ c ≠ 34 ∧ c ≠ 60) ∧
    (∀ q, r.query = some q → ∀ c ∈ q, targetByteOk c = true)

/--SECONDARY SPEC
**R18. No response splitting.** A rendered response head has exactly one line per header
plus the status line and the empty line: header names are reduced to token bytes (`tchar`) and
values to legal field bytes (no NUL, CR or LF), so no value from a client, a file name or the configuration can add a header
or end the head early.
Source: RFC 9112 §4–§5; CWE-113.
-/
def R18_no_response_splitting : Prop :=
  ∀ (code : Nat) (hs : List (Bytes × Bytes)),
    (renderHead code hs).count 10 = hs.length + 2 ∧
    (∀ n, ∀ c ∈ cleanName n, c ≠ 0 ∧ c ≠ 10 ∧ c ≠ 13 ∧ c ≠ 32 ∧ c ≠ 58) ∧
    (∀ n, ∀ c ∈ cleanName n, isTChar c = true) ∧
    (∀ v, ∀ c ∈ cleanValue v, c ≠ 0 ∧ c ≠ 10 ∧ c ≠ 13)

/--SECONDARY SPEC
**R32. Error answers keep their headers, and logs cannot be forged.** Every 405 the server
sends carries `Allow: GET, HEAD`, also when an `error_page` answers it with a listing or a page;
an `error_page` file sent for an error carries that error's own headers from the location that
raised it (`WWW-Authenticate` for a 401 from `auth_basic`, `Allow` for a 405), as nginx does:
some hop of the request, on a path of safe segments, was answered with that error by `routeAuth`
or refused with it by its `limit_req`/`limit_conn` limit (the status the limiter's gates
recorded, R57), and the headers are that path's location's. In
the logs, every request byte is escaped to printable ASCII without `"`, so an access-log line is
exactly one line whatever the request line, `Referer` and `User-Agent` carry, and the
redirection-cycle error message is one printable line.
Source: RFC 9110 §11.6.1, §15.5.2, §15.5.6; nginx `error_page`, `log_format escape=default`;
CWE-117.
-/
def R32_errors_and_logs : Prop :=
  ∀ (h : HttpConf) (port : Nat) (req : Request) (vars : Server → Vars)
     (users : Bytes → List (Bytes × Bytes)) (o : Bytes → Option Kind),
    (∀ ct body ex, (serveRequest h port req vars users).run o = .simple 405 ct body ex →
      (b!"Allow", b!"GET, HEAD") ∈ ex) ∧
    (∀ dir uri ex, (serveRequest h port req vars users).run o = .listing dir uri 405 ex →
      (b!"Allow", b!"GET, HEAD") ∈ ex) ∧
    (∀ p size mtime eff code ex,
      (serveRequest h port req vars users).run o = .file p size mtime eff (some (code, ex)) →
      ∃ sv, ∃ np : NPath, ∃ req' v', selectServer h.servers port req.host = some sv ∧
        (∀ s ∈ np.segs, Safe s) ∧
        ((routeAuth h sv req' v' np users (header? req.headers b!"authorization")).run o = .error code ∨
          ∃ n, (vars sv).gates.refusedAt n = some code) ∧
        ex = errorExtraHeaders
          (effective h sv ((selectLocation sv.locations np.uri).getD defaultLocation)) code) ∧
    (∀ b, ∀ c ∈ logEscape b, 32 ≤ c ∧ c < 127 ∧ c ≠ 34) ∧
    (∀ peer time reqLine status sent referer ua,
      (accessLine peer time reqLine status sent referer ua).count 10 = 1 ∧
      (accessLine peer time reqLine status sent referer ua).getLast? = some 10) ∧
    (∀ uri, ∀ c ∈ cycleLogLine uri, 32 ≤ c ∧ c < 127)

/--SECONDARY SPEC
**R70. Every field line the server writes matches the RFC's grammar, and reads back.** RFC 9110
§2.2: "A sender MUST NOT generate protocol elements that do not match the grammar defined by the
corresponding ABNF rules"; §5.1, §5.5, §5.6.2; RFC 9112 §5. Every response head (`renderHead`, the
only writer of response heads: R18, R40c, R43) is the status line, one `field-line` per field and
the empty line, and so is every request head towards an upstream (`proxyHead`): for every list of
fields, whatever bytes they hold (operator text from `add_header`, `proxy_set_header` or a
`return` URL, the client's bytes, a relayed upstream value), the name is a `token` and the value a
`field-value` without leading or trailing whitespace, and no line can be split or folded (no
`obs-fold`, which only a recipient may meet). §2.3: a recipient must parse every element as long
as the ones it generates; the server's own field parser reads every line it writes back as the
name (lower-cased) and the value, whatever their length.
Source: RFC 9110 §2.2, §2.3, §5.1, §5.5, §5.6.2; RFC 9112 §2.1, §5; CWE-113.
-/
def R70_field_grammar : Prop :=
    (∀ (code : Nat) (hs : List (Bytes × Bytes)), ∃ ls : List Bytes,
      renderHead code hs = statusLine code ++ ls.flatten ++ [13, 10] ∧ ls.length = hs.length ∧
      ∀ l ∈ ls, FieldLineRfc l) ∧
    (∀ (method target : Bytes) (fs : List (Bytes × Bytes)), ∃ ls : List Bytes,
      proxyHead method target fs = upstreamLine method target ++ ls.flatten ++ [13, 10] ∧
      ls.length = fs.length ∧ ∀ l ∈ ls, FieldLineRfc l) ∧
    (∀ f : Bytes × Bytes, renderField f = cleanName f.1 ++ [58, 32] ++ cleanValue f.2 ++ [13, 10] ∧
      parseField (cleanName f.1 ++ [58, 32] ++ cleanValue f.2) =
        some (lowerB (cleanName f.1), cleanValue f.2))

end LeanNginxSpec
