import SPEC.LeanNginxSpec.Vocabulary

/-!
# Security: Open redirects

Open redirects: a client cannot steer a redirect to a host of its choice.
-/

set_option linter.unusedVariables false

namespace LeanNginxSpec
open LeanNginx LeanNginx.Proofs

/--PRIMARY SPEC
Routing answers with a redirect only for a configured 'return' with a redirect code (301, 302, 303,
307, 308), whose Location is its text with variables filled in, or for a directory requested
without its final '/', redirected (301) to the same path plus '/' with the request's own query. The
Location header carries that value exactly as written.

**R33. A `Location` comes only from the configuration or the directory slash, and stays on
this server unless the configuration says otherwise.** Routing answers with a redirect only for a
`return` with a redirect code (301, 302, 303, 307, 308), whose `Location` is its text with
variables expanded (R25: neither `$server_name` nor `$request_uri` can name a host the client
chose), or for a directory requested without its trailing slash, redirected to the same path plus
`/` (percent-encoded; R3: it starts with exactly one `/`) with the request's own query. The
`Location` header is that value as written: a path stays a relative reference (RFC 9110 §10.2.2),
so nothing from the request's `Host` reaches a `Location` unless the configuration writes `$host`
(as with nginx's `absolute_redirect off`; issue #8).
Source: RFC 9110 §10.2.2, §15.4; nginx `return`, `absolute_redirect`; CWE-601. primary-spec -/
def R33_redirects : Prop :=
    (∀ (h : HttpConf) (sv : Server) (req : Request) (v : Vars) (np : NPath)
      (o : Bytes → Option Kind) (c : Nat) (loc : Bytes),
      (route h sv req v np).run o = .redirect c loc →
      let l := (selectLocation sv.locations np.uri).getD defaultLocation
      (∃ t, (sv.ret = some (c, some t) ∨ (sv.ret = none ∧ l.ret = some (c, some t))) ∧
        redirectCodes.contains c = true ∧ loc = expand v t) ∨
      (sv.ret = none ∧ l.ret = none ∧ c = 301 ∧
        loc = withQuery (percentEncode (np.uri ++ [47])) req.query)) ∧
    (∀ (c : ServeCtx) (np : NPath) (q : Option Bytes) (m : Bytes)
      (err : Option (Nat × List (Bytes × Bytes))) (code : Nat) (loc : Bytes),
      ∃ (body : Bytes) (hs : List (Bytes × Bytes)), hopOf c np q m err (.redirect code loc) =
        .final (.simple code b!"text/html" body ((b!"Location", loc) :: hs)))

/--PRIMARY SPEC
The variables $server_name and $request_uri read the server name and the request address that the
server recorded for the request, and that request address, taken from the request line, always
starts with '/', even for 'GET http://evil.com/x' (where it is '/x'), so it cannot name a host.
Filling in these recorded values is done by the server's unverified input/output part.

**R25. `$server_name` comes from the configuration, and `$request_uri` never names a host.**
`$server_name` is the `serverName` the server sets from the chosen `server` block (its first
name). `$request_uri` is the `requestUri` the server sets from the request's `originTarget`, which
always starts with `/`: for `GET http://evil.com/x HTTP/1.1` it is `/x`. So
`return 301 https://$server_name$request_uri;` cannot be steered to a host the client names
(open redirect, cache poisoning).
Source: nginx `$server_name`, `$request_uri`; RFC 9112 §3.2.2; CWE-601. primary-spec -/
def R25_server_name_from_config : Prop :=
    (∀ v : Vars, v.lookup b!"server_name" = some v.serverName) ∧
    (∀ v : Vars, v.lookup b!"request_uri" = some v.requestUri) ∧
    (∀ (head : Bytes) (r : Request), parseRequest head = .ok r → r.originTarget.head? = some 47)

end LeanNginxSpec
