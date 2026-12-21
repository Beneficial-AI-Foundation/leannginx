import LeanNginxSpec.Vocabulary
/-!
# Secondary specs: Responses

The requirements these primary specs are made of, each stated in full as a `def … : Prop`
with its requirement text (sentence, details, source). The statements are those of
`SRC/LEAN/PROOFS/LeanNginx/Requirements.lean`; the proof of each spec, under the same name in
`SRC/LEAN/PROOFS/LeanNginxProofs/SECONDARY_SPECS/Responses.lean`, is that theorem, so Lean checks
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
**R19. Every response says where it ends, and an error status is an error.** A response with
an in-memory body (`return`, error pages, listings) and a bodyless status (1xx, 204, 304) is its
head alone, with no `Content-Length` and no body; a 205 has `Content-Length: 0` and no body (R38);
any other carries `Content-Length` equal to its body length (and a `Content-Type` unless it has
none: nginx sends no type with a status it has no page for, `ctypeField`), and the body follows
unless the request was HEAD. Every file answer (whole, one part, or 416) carries a
`Content-Length` equal to the bytes that go with it; a multipart answer's is that of the body
built for it (R50). The decimal numbers the
server writes read back as the numbers it means. `return` only produces 200–599 or 444, and every
error routing produces is a 4xx or 5xx (400, 403, 404, 405, 500, or a `try_files … =code` clamped
to 400–599), unless it is a text-less `return code;`, which answers with the configured code.
Source: RFC 9110 §6.4.1, §8.6, §9.3.2, §15.5.17; RFC 9112 §6.3; nginx `return`, `try_files`.
-/
def R19_response_framing : Prop :=
    (∀ head code pre ct body post, bodyless code = true →
      simpleWire head code pre ct body post = renderHead code (pre ++ post)) ∧
    (∀ head code pre ct body post, bodyless code = false → code ≠ 205 →
      simpleWire head code pre ct body post =
        renderHead code (pre ++ ctypeField ct ++ [(b!"Content-Length", decDigits body.length)] ++ post) ++
          (if head then [] else body)) ∧
    (∀ mime size tag lm rr, (∀ ps, rr ≠ .multi ps) →
      (b!"Content-Length", decDigits (((rangeResponse mime size tag lm rr).body.map (·.2)).getD 0)) ∈
        (rangeResponse mime size tag lm rr).headers) ∧
    (∀ n, n < 10 ^ 18 → parseNat? (decDigits n) = some n) ∧
    (∀ args c t, parseReturn args = .ok (c, t) → (200 ≤ c ∧ c ≤ 599) ∨ c = 444) ∧
    (∀ (h : HttpConf) (sv : Server) (req : Request) (v : Vars) (np : NPath)
      (o : Bytes → Option Kind) (c : Nat), (route h sv req v np).run o = .error c →
      let l := (selectLocation sv.locations np.uri).getD defaultLocation
      (400 ≤ c ∧ c ≤ 599) ∨ sv.ret = some (c, none) ∨ (sv.ret = none ∧ l.ret = some (c, none)))

/--SECONDARY SPEC
**R26. Small RFC MUSTs.** `100 Continue` is only ever wanted for an HTTP/1.1 client
(RFC 9110 §10.1.1). A 405 from routing carries `Allow: GET, HEAD` (§15.5.6). Every `401`
challenge header is a token name with a legal value (§11.6.1).
Source: RFC 9110.
-/
def R26_rfc_musts : Prop :=
    (∀ r : Request, r.wants100Continue = true → r.minor = 1) ∧
    (∀ eff : Settings, (b!"Allow", b!"GET, HEAD") ∈ errorExtraHeaders eff 405) ∧
    (∀ eff : Settings, ∀ hv ∈ authChallenge eff, isToken hv.1 = true ∧ validValue hv.2 = true)

/--SECONDARY SPEC
**R40c. Generated heads follow the grammar.** Every response head starts with `HTTP/1.1`, a
space, the code, a space (also with no reason phrase), the reason and CRLF; each field line is
the name's `tchar`s, `:`, one space, the value and CRLF (no whitespace before the colon); the byte
after the status line is never a space or tab. A HEAD request for a file gets the status and
fields a GET gets (the same `Content-Length`, a range included: a 206 head for a satisfiable
`Range`, as nginx sends) and no body; a 304 for a file has no
`Content-Length` and no body. A file answer without `add_header` names no field twice. The list
fields the server writes (`Allow`, `Vary`, `Connection`) have no empty elements. `Server` is the
bare product name. The `Basic` challenge is `Basic realm="…"`: one parameter, no whitespace around
`=`, its realm a well-formed quoted-string from which a recipient reads back the configured realm
(quotes and control bytes removed); a backslash is sent as a quoted-pair (it used to escape the
closing quote).
Not covered: `add_header` (operator text, which may repeat a generated field, as in nginx), the
field set of in-memory answers beyond R18/R19 (a configured `return 401`, which would have no
challenge, is refused by `nginx -t`, R72).
Source: RFC 9110 §5.3, §5.6.1.1, §5.6.3, §6.2, §8.6, §10.1.5, §11.2, §11.5; RFC 9112 §2.2, §4.
-/
def R40c_generated_heads : Prop :=
    (∀ code hs, renderHead code hs =
      b!"HTTP/1.1 " ++ decDigits code ++ [32] ++ reason code ++ [13, 10] ++
        hs.flatMap renderField ++ [13, 10]) ∧
    (∀ f : Bytes × Bytes, renderField f = cleanName f.1 ++ [58, 32] ++ cleanValue f.2 ++ [13, 10] ∧
      ∀ c ∈ cleanName f.1, isTChar c = true ∧ isWS c = false) ∧
    (∀ code hs, ∀ c, ((renderHead code hs).drop (statusLine code).length).head? = some c →
      isWS c = false) ∧
    (∀ types (req : Request) path size mtime now eff err,
      filePlan types { req with method := b!"HEAD" } path size mtime now eff err =
        match filePlan types { req with method := b!"GET" } path size mtime now eff err with
        | .plain st hs _ => .plain st hs none
        | .gzip l hd _ => .gzip l hd false
        | .page c ex => .page c ex
        | .multipart m sz hs ps _ => .multipart m sz hs ps false) ∧
    (∀ types req path size mtime now (eff : Settings) hs body,
      (∀ e ∈ eff.addHeaders.getD [], wireName e.1 ≠ b!"content-length") →
      filePlan types req path size mtime now eff none = .plain 304 hs body →
      hs.filter (fun f => wireName f.1 == b!"content-length") = [] ∧ body = none) ∧
    (∀ types req path size mtime now (eff : Settings) tokens date keep,
      eff.addHeaders.getD [] = [] →
      (∀ st hs b, filePlan types req path size mtime now eff none = .plain st hs b →
        ((baseHeaders tokens date ++ hs ++ [connHeader keep]).map (fun f => wireName f.1)).Nodup) ∧
      (∀ l hd sb, filePlan types req path size mtime now eff none = .gzip l hd sb → ∀ z,
        ((baseHeaders tokens date ++ hd z ++ [connHeader keep]).map (fun f => wireName f.1)).Nodup)) ∧
    ((∀ code, ∀ f ∈ allowFor code, f.2 = b!"GET, HEAD") ∧
      (∀ eff code, ∀ f ∈ errorExtraHeaders eff code, f.1 = b!"Allow" → f.2 = b!"GET, HEAD") ∧
      (∀ mime size mtime z vary, ∀ f ∈ gzipHeaders mime size mtime z vary,
        f.1 = b!"Vary" → f.2 = b!"Accept-Encoding") ∧
      (∀ keep, (connHeader keep).2 = b!"keep-alive" ∨ (connHeader keep).2 = b!"close") ∧
      (∀ v ∈ [b!"GET, HEAD", b!"Accept-Encoding", b!"keep-alive", b!"close"],
        ∀ e ∈ splitOnByte 44 v, trimWS e ≠ [])) ∧
    (∀ tokens date, (serverName tokens = b!"leannginx" ∨ serverName tokens = b!"leannginx/1.0.0") ∧
      baseHeaders tokens date = [(b!"Server", serverName tokens), (b!"Date", date)]) ∧
    (∀ (eff : Settings) realm, eff.authBasic = some (some realm) →
      authChallenge eff =
        [(b!"WWW-Authenticate", b!"Basic realm=" ++ [34] ++ realmQuoted realm ++ [34])] ∧
      qsBody (realmQuoted realm) = true ∧
      qsUnescape (realmQuoted realm) = realm.filter (fun c => c != 34 && fieldByteOk c))

/--SECONDARY SPEC
**R51. Where nginx's answer is as correct, leannginx answers the same.** A fragment in the
request target is dropped (`GET /a.txt#frag` asks for `/a.txt`; the request's target is the bytes
before the first `#`). Status lines and pages use nginx's words: 302 is "Moved Temporarily" on
the status line and "302 Found" on its page, 401's page says "401 Authorization Required"; a
status nginx has no page for (418, …) is answered with an empty body and no `Content-Type`; 412
and 416 answers carry nginx's page. (Also, not in the statement: a `return` text is typed by the
URI's extension; an `error_page` file carries its `ETag`, `filePlan_error`.)
Source: RFC 3986 §3.5; RFC 9110 §15; nginx `ngx_http_special_response.c`.
-/
def R51_nginx_compat : Prop :=
    (parseRequest b!"GET /a.txt#frag HTTP/1.1\r\nHost: x").toOption.map (·.path) = some b!"/a.txt" ∧
    (∀ t, ∃ f, t = dropFragment t ++ f ∧ (35 : UInt8) ∉ dropFragment t ∧
      (f = [] ∨ f.head? = some 35)) ∧
    statusLine 302 = b!"HTTP/1.1 302 Moved Temporarily\r\n" ∧
    pageReason 302 = b!"Found" ∧ pageReason 401 = b!"Authorization Required" ∧
    errorBody 418 true = ([], []) ∧ hasPage 412 = true ∧ hasPage 416 = true ∧
    (∀ code tokens, hasPage code = false → errorBody code tokens = ([], []))

/--SECONDARY SPEC
**R72. A configuration cannot make a 401 without a challenge.** RFC 9110 §11.6.1, §15.5.2: a
server generating a 401 must send `WWW-Authenticate` with at least one challenge. The 401s
`auth_basic` makes carry `Basic realm=…` (R26, R32). No other source of the server's own answers
can be 401: `nginx -t` refuses `return 401` and `limit_req_status`/`limit_conn_status 401` (nginx
accepts them and sends a 401 without a challenge) and a literal `try_files … =401`; a `=` code
taken from a variable that comes to 401 (`try_files /nope $args;` with `GET /tf/?=401`) answers
500. (A 401
relayed from an upstream is the upstream's, with its own fields, R31.)
Over the whole serving loop: for every configuration whose `return`s are not 401 (`RetFree`:
every accepted configuration, and every server a connection sees), every request, file system and
limiter state whose decisions are not `refused 401`, every answer `serveRequest` gives with status
401 — an in-memory error, a listing, or an `error_page` file answering a 401, after any number of
internal redirects — carries `WWW-Authenticate: Basic realm="…"`.
Source: RFC 9110 §11.6.1, §15.5.2; nginx `return`, `limit_req_status`, `try_files`.
-/
def R72_no_bare_401 : Prop :=
    (∀ (args : List Bytes) (c : Nat) (t : Option Bytes), parseReturn args = .ok (c, t) → c ≠ 401) ∧
    (∀ c : Bytes, tryFilesCode c ≠ 401) ∧
    (∀ (d : Directive) (n : Nat), limitStatusArg d = .ok n → n ≠ 401) ∧
    (parseReturn [b!"401"] = .error "invalid return code" ∧ tryFilesCode b!"401" = 500 ∧
      parseReturn [b!"403"] = .ok (403, none)) ∧
    (∀ (h : HttpConf) (port : Nat) (req : Request) (vars : Server → Vars)
      (users : Bytes → List (Bytes × Bytes)) (o : Bytes → Option Kind),
      (∀ sv ∈ h.servers, RetFree sv) →
      (∀ sv, (vars sv).gates.req ≠ .refused 401 ∧ (vars sv).gates.conn ≠ .refused 401) →
      ((serveRequest h port req vars users).run o).Challenged) ∧
    (∀ (ds : List Directive) (cfg : Config) (w : List String), elabConfig ds = .ok (cfg, w) →
      ∀ sv ∈ cfg.http.servers, RetFree sv) ∧
    (∀ (h : HttpConf) (la : ClientAddr) (port : Nat), (∀ sv ∈ h.servers, RetFree sv) →
      ∀ sv ∈ (h.atLocal la port).servers, RetFree sv)

end LeanNginxSpec
