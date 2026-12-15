import LeanNginxSpec.Vocabulary
/-!
# Secondary specs: Redirects

The requirements these primary specs are made of, each stated in full as a `def … : Prop`
with its requirement text (sentence, details, source). The statements are those of
`SRC/LEAN/PROOFS/LeanNginx/Requirements.lean`; the proof of each spec, under the same name in
`SRC/LEAN/PROOFS/LeanNginxProofs/SECONDARY_SPECS/Redirects.lean`, is that theorem, so Lean checks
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
**R25. `$server_name` comes from the configuration, and `$request_uri` never names a host.**
`$server_name` is the `serverName` the server sets from the chosen `server` block (its first
name). `$request_uri` is the `requestUri` the server sets from the request's `originTarget`, which
always starts with `/`: for `GET http://evil.com/x HTTP/1.1` it is `/x`. It may start with `//`
(`GET //evil.com/x`), so `$request_uri` alone is not a safe `Location`: R33 says how every
redirect is made safe (`redirectTarget`), and `nginx -t` refuses `$server_name` in a redirect of
a server without a name. So `return 301 https://$server_name$request_uri;` cannot be steered to a
host the client names (open redirect, cache poisoning).
Not covered: that the shell fills `serverName` and `requestUri` this way (`Main.lean`, outside
this contract, item 1).
Source: nginx `$server_name`, `$request_uri`; RFC 9112 §3.2.2; CWE-601.
-/
def R25_server_name_from_config : Prop :=
    (∀ v : Vars, v.lookup b!"server_name" = some v.serverName) ∧
    (∀ v : Vars, v.lookup b!"request_uri" = some v.requestUri) ∧
    (∀ (head : Bytes) (r : Request), parseRequest head = .ok r → r.originTarget.head? = some 47)

/--SECONDARY SPEC
**R33. A `Location` comes only from the configuration or the directory slash, and stays on
this server unless the configuration says otherwise.** Routing answers with a redirect only for a
`return` with a redirect code (301, 302, 303, 307, 308), whose `Location` is `redirectTarget` of
its text, or for a directory requested without its trailing slash, redirected to the same path
plus `/` (percent-encoded) with the request's own query (`dirRedirect`, which for every path
`normalizePath` gives except `/` and a query of URL bytes is exactly that). Every such `Location`
has only printable bytes (a space, control byte or DEL is percent-encoded, never dropped; in the
decoded `$uri`, `$document_uri` and regex captures `%`, `?`, `#` and `\` are percent-encoded as
well, `redirectVars`, so the `Location` names the path they hold) and is a path with exactly one
leading `/`
(never `//` or `/\`, which a browser reads as another host), or `scheme://` followed by a
non-empty host (its first byte not `:`), or a relative path without a scheme; it is absolute only
when the configured text writes `scheme://` (or `$scheme://`). An absolute `Location` never
carries userinfo (`@`) and its authority never ends early: whatever the request, the authority is
the text's own (`authText`, a written host or `$host`/`$server_name`, optionally followed by
`:$server_port`, with `@ / \ ? #` of a value percent-encoded) and what follows it starts a path,
query or fragment (a variable right
after the host gets a `/`: `https://example.com$args` with `?@evil.com/x` gives
`https://example.com/@evil.com/x`). A host written out in the text is the `Location`'s host for
every request, and `nginx -t` accepts a redirect text only if its host is `$host`,
`$server_name` or written out non-empty, without `@` and without a space or control byte. So `return 302 $request_uri;` answers `GET //evil.com/` with `/evil.com/`, and
`https://$server_name$request_uri` cannot become `https:////evil.com/x` (`nginx -t` refuses it
in a server without a name). For every configuration, request, credential and file system, every
`Location` field of an in-memory answer the shell sends (`answerRequest`) is such a value, or the
operator's own literal of the chosen server: an `error_page` URL or an `add_header` entry.
Nothing from the request's `Host` reaches a `Location` unless the configuration writes `$host`
(paths stay relative references, RFC 9110 §10.2.2, as with nginx's `absolute_redirect off`).
Not covered: `Location` fields of proxied answers (the upstream's, relayed as R31 and R40d say)
and of `add_header` on file answers (configuration literals).
Source: RFC 9110 §10.2.2, §15.4; RFC 3986 §3; WHATWG URL; nginx `return`, `absolute_redirect`;
CWE-601.
-/
def R33_redirects : Prop :=
    (∀ (h : HttpConf) (sv : Server) (req : Request) (v : Vars) (np : NPath)
      (o : Bytes → Option Kind) (c : Nat) (loc : Bytes),
      (route h sv req v np).run o = .redirect c loc →
      let l := (selectLocation sv.locations np.uri).getD defaultLocation
      (∃ t, (sv.ret = some (c, some t) ∨ (sv.ret = none ∧ l.ret = some (c, some t))) ∧
        redirectCodes.contains c = true ∧ loc = redirectTarget v t) ∨
      (sv.ret = none ∧ l.ret = none ∧ c = 301 ∧
        loc = dirRedirect np req.query)) ∧
    (∀ (c : ServeCtx) (np : NPath) (q : Option Bytes) (m : Bytes)
      (err : Option (Nat × List (Bytes × Bytes))) (code : Nat) (loc : Bytes),
      ∃ (body : Bytes) (hs : List (Bytes × Bytes)), hopOf c np q m err (.redirect code loc) =
        .final (.simple code b!"text/html" body ((b!"Location", loc) :: hs))) ∧
    (∀ (abs : Bool) (e : Bytes),
      (∀ c ∈ redirectLocation abs e, locByteOk c = true) ∧
      ((∃ rest, redirectLocation abs e = 47 :: rest ∧ ∀ c, rest.head? = some c → isSlashB c = false) ∨
       (∃ s a rest, splitScheme (redirectLocation abs e) = some (s, 47 :: 47 :: a :: rest) ∧
          authEndB a = false) ∨
       (splitScheme (redirectLocation abs e) = none ∧
          ∀ c, (redirectLocation abs e).head? = some c → isSlashB c = false)) ∧
      (∀ s r, splitScheme (redirectLocation abs e) = some (s, r) →
        abs = true ∧ redirectLocation abs e = locEncode e)) ∧
    (∀ (v : Vars) (t : Bytes), schemePrefix t = none →
      redirectTarget v t = redirectLocation false (expand (redirectVars v) t)) ∧
    (∀ (v : Vars) (t : Bytes) (sch : Option Bytes) (rest : Bytes), schemePrefix t = some (sch, rest) →
      redirectTarget v t = redirectLocation true (sch.getD (schemeOf v) ++ b!"://" ++
        authEncode (expand (redirectVars v) (authText rest).1) ++
        pathStart (expand (redirectVars v) (authText rest).2))) ∧
    (∀ (v : Vars) (t s r : Bytes), splitScheme (redirectTarget v t) = some (s, r) →
      ∃ a rest, r = 47 :: 47 :: (a ++ rest) ∧ a ≠ [] ∧ a.head? ≠ some 58 ∧
        (∀ x ∈ a, authBad x = false) ∧ (∀ x, rest.head? = some x → authEndB x = true)) ∧
    (∀ (v : Vars) (c : UInt8) (s a r : Bytes), isAlpha c = true →
      (∀ x ∈ c :: s, schemeByte x = true) → a ≠ [] → a.head? ≠ some 58 →
      (∀ x ∈ a, authBad x = false ∧ locByteOk x = true ∧ x ≠ 36) →
      (∀ x, r.head? = some x → authEndB x = true ∨ x = 36) →
      ∃ rest, redirectTarget v (c :: s ++ b!"://" ++ a ++ r) = c :: s ++ b!"://" ++ a ++ rest ∧
        ∀ x, rest.head? = some x → authEndB x = true) ∧
    (∀ (v : Vars) (t s rest : Bytes), redirectTextError t = none →
      schemePrefix t = some (some s, rest) → (leadingVar rest).1 = [] →
      ∃ loc, redirectTarget v t = s ++ b!"://" ++ (authText rest).1 ++ loc ∧
        ∀ x, loc.head? = some x → authEndB x = true) ∧
    (∀ (np : NPath) (q : Option Bytes) (s : Bytes) (rest : List Bytes),
      np.segs = s :: rest → s ≠ [] → 47 ∉ s → (∀ b, q = some b → ∀ c ∈ b, locByteOk c = true) →
      dirRedirect np q = withQuery (percentEncode (np.uri ++ [47])) q) ∧
    (∀ (h : HttpConf) (port : Nat) (tls : Bool) (sni : Option Bytes) (req : Request)
      (vars : Server → Vars) (users : Bytes → List (Bytes × Bytes)) (o : Bytes → Option Kind)
      (code : Nat) (ct body : Bytes) (ex : List (Bytes × Bytes)),
      (answerRequest h port tls sni req vars users).run o = .simple code ct body ex →
      ∀ fld ∈ ex, wireName fld.1 = b!"location" →
        (∃ abs e, fld.2 = redirectLocation abs e) ∨
        ∃ sv, selectServer h.servers port req.host = some sv ∧ ∃ np : NPath,
          (∃ k, ((effective h sv ((selectLocation sv.locations np.uri).getD defaultLocation)).errorPages.getD
            []).lookup k = some fld.2) ∨
          fld ∈ (effective h sv ((selectLocation sv.locations np.uri).getD defaultLocation)).addHeaders.getD
            []) ∧
    (∀ loc : Bytes, (∀ c ∈ loc, locByteOk c = true) → cleanValue loc = loc) ∧
    (∀ ds cfg w, elabConfig ds = .ok (cfg, w) →
      ∀ sv ∈ cfg.http.servers, ∀ t, serverNameRedirect sv = some t → sv.primaryName ≠ [])

end LeanNginxSpec
