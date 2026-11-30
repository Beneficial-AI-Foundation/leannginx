import LeanNginx.Spec
import LeanNginx.Proofs.Config
/-!
# leannginx specification: configuration elaboration

The security requirements (R7, R14, R15, …) are stated about the *elaborated* configuration
(`Config`, `Settings`, `Location`). This file proves that elaboration is faithful to the text of
`nginx.conf`: the lexer decodes quoted strings as nginx does, every directive is either honoured
or refused (nothing is silently dropped), single-valued directives cannot be given twice, and the
`auth_basic` that guards a location is exactly the one written in its block, its server's block or
the `http` block, nearest first.

Section 1 pins the fixed behaviour on concrete texts (`decide +kernel`); the later sections are
theorems over all configurations.
-/

set_option linter.unusedSimpArgs false

namespace LeanNginx.Spec
open LeanNginx LeanNginx.Proofs

/-! ## 1. Vectors (nginx: `ngx_conf_file.c`, `ngx_http_core_module.c`; `nginx -t`) -/

/-- **Quoted strings decode like nginx's.** `\"`, `\'`, `\\`, `\n`, `\t`, `\r` are escapes; any
other backslash is kept, so `"\d"` stays `\d` (it used to become `d`, which turned
`location ~ "^/admin/\d+"` into `^/admin/d+`: the guarded location never matched, failing open). -/
theorem vector_lex_escapes :
    lex b!"\"\\d\" '\\'' \"a\\\"b\\n\" \"\\\\\" \"\\.\"" =
      .ok [.word b!"\\d", .word b!"'", .word b!"a\"b\n", .word b!"\\", .word b!"\\."] := by
  decide +kernel

/-- The regex location from the audit: its URI keeps `\d` and the compiled regex matches
`/admin/42`, so the `auth_basic` in it applies. -/
theorem vector_regex_location_escape :
    (firstLocs b!"http { server { location ~ \"^/admin/\\d+\" { auth_basic a; } } }").map
      (fun ls => ls.map fun l =>
        (l.uri, match l.kind with | .regex re => regexMatches re b!"/admin/42" | _ => false)) =
      some [(b!"^/admin/\\d+", true)] := by
  decide +kernel

/-- **Duplicate locations are refused** (nginx: "duplicate location"): two prefix locations, or a
prefix and a `^~` location, with the same URI; `=` locations have their own namespace and regex
locations are never duplicates. -/
theorem vector_duplicate_location :
    elabOk b!"http { server { location /a { } location /a { auth_basic x; } } }" = false ∧
    elabOk b!"http { server { location /a { } location ^~ /a { } } }" = false ∧
    elabOk b!"http { server { location = /a { } location = /a { } } }" = false ∧
    elabOk b!"http { server { location = /a { } location /a { } } }" = true ∧
    elabOk b!"http { server { location ~ ^/a { } location ~ ^/a { } } }" = true := by
  decide +kernel

/-- **Single-valued directives may be given once per block** (nginx: "is duplicate"). -/
theorem vector_duplicate_directives :
    elabOk b!"http { server { root /a; root /b; } }" = false ∧
    elabOk b!"http { server { location /x/ { alias /a/; alias /b/; } } }" = false ∧
    elabOk b!"http { server { location /x { auth_basic a; auth_basic b; } } }" = false ∧
    elabOk b!"http { server { location /x { auth_basic_user_file a; auth_basic_user_file b; } } }" = false ∧
    elabOk b!"http { server { location /x { proxy_pass http://a; proxy_pass http://b; } } }" = false ∧
    elabOk b!"http { server { location /x { try_files a b; try_files c d; } } }" = false ∧
    elabOk b!"worker_processes 1; worker_processes 2; http { }" = false ∧
    -- different blocks are different levels: allowed
    elabOk b!"http { auth_basic a; server { auth_basic b; location /x { auth_basic off; } } }" = true := by
  decide +kernel

/-- **The first `return` wins** (nginx's rewrite phase stops at it); later ones are still checked.
`index` accumulates, as in nginx. -/
theorem vector_return_first_index_accumulates :
    (firstLocs b!"http { server { location /x { return 200 a; return 301 http://b; } } }").map
      (fun ls => ls.map (·.ret)) = some [some (200, some b!"a")] ∧
    elabOk b!"http { server { location /x { return 200 a; return 99; } } }" = false ∧
    (cfgOf b!"http { server { index a.html; index b.html; } }").map
      (fun c => c.http.servers.map (·.s.index)) = some [some [b!"a.html", b!"b.html"]] := by
  decide +kernel

/-- **`events` is a closed, top-level block.** Allowed only at main level and once; inside it only
the event-loop directives nginx has there. `worker_connections` sets the limit. -/
theorem vector_events :
    elabOk b!"http { server { events { } } }" = false ∧
    elabOk b!"http { events { } }" = false ∧
    elabOk b!"events { } events { } http { }" = false ∧
    elabOk b!"events { foo 1; } http { }" = false ∧
    elabOk b!"events { sendfile on; } http { }" = false ∧
    elabOk b!"http { worker_connections 10; }" = false ∧
    elabOk b!"events { use epoll; multi_accept on; accept_mutex off; } http { }" = true ∧
    (cfgOf b!"events { worker_connections 1024; } http { }").map (·.workerConnections) = some 1024 := by
  decide +kernel

/-- **Settings that would be accepted but not enforced are refused**: `client_max_body_size`
below `http` (only the `http` value is enforced), `ssl_certificate` in a location; and blocks
that take no arguments refuse them. -/
theorem vector_misplaced :
    elabOk b!"http { client_max_body_size 1m; }" = true ∧
    elabOk b!"http { server { client_max_body_size 1m; } }" = false ∧
    elabOk b!"http { server { location / { client_max_body_size 1m; } } }" = false ∧
    elabOk b!"http { server { location / { ssl_certificate a; } } }" = false ∧
    elabOk b!"http { server foo { } }" = false ∧
    elabOk b!"http foo { }" = false ∧
    elabOk b!"events foo { } http { }" = false := by
  decide +kernel

/-- **`try_files … =code` takes a literal status an error page can carry** (300..599, not 304);
no variables. Empty `root`/`alias` are refused. -/
theorem vector_try_files_code_paths :
    elabOk b!"http { server { location / { try_files $uri =404; } } }" = true ∧
    elabOk b!"http { server { location / { try_files $uri =$x; } } }" = false ∧
    elabOk b!"http { server { location / { try_files $uri =200; } } }" = false ∧
    elabOk b!"http { server { location / { try_files $uri =304; } } }" = false ∧
    elabOk b!"http { server { location / { try_files $uri =1000; } } }" = false ∧
    elabOk b!"http { server { root \"\"; } }" = false ∧
    elabOk b!"http { server { location /a/ { alias \"\"; } } }" = false := by
  decide +kernel

/-- **The last `types` mapping of an extension wins**, within a block and across blocks, as in
nginx; `List.lookup` on the elaborated table finds it. -/
theorem vector_types_last_wins :
    (cfgOf b!"http { types { text/a x; text/b x; } types { text/c y; text/d X; } }").map
      (fun c => (c.http.types.lookup b!"x", c.http.types.lookup b!"y")) =
      some (some b!"text/d", some b!"text/c") := by
  decide +kernel

/-- A no-effect directive cannot hide a block (which could contain anything), and access-control
directives leannginx does not implement are refused, not ignored. -/
theorem vector_closed_world :
    elabOk b!"http { sendfile on { allow all; } }" = false ∧
    elabOk b!"http { server { location / { allow 10.0.0.0/8; deny all; } } }" = false ∧
    elabOk b!"http { server { location / { satisfy any; } } }" = false ∧
    elabOk b!"http { server { location / { proxy_set_header X-Forwarded-For $remote_addr; } } }" = false ∧
    elabOk b!"http { charset utf-8; sendfile on; }" = true := by
  decide +kernel


/-! ## 2. Inheritance: `http` → `server` → `location` (nginx docs: "inherited from the previous
configuration level if and only if there are no … directives defined on the current level") -/

/-- **Every effective setting comes from the nearest level that sets it**: the location's own
value, else the server's, else the http block's. -/
theorem effective_nearest (h : HttpConf) (sv : Server) (l : Location) :
    let e := effective h sv l
    e.root = (l.s.root <|> (sv.s.root <|> h.s.root)) ∧
    e.index = (l.s.index <|> (sv.s.index <|> h.s.index)) ∧
    e.autoindex = (l.s.autoindex <|> (sv.s.autoindex <|> h.s.autoindex)) ∧
    e.addHeaders = (l.s.addHeaders <|> (sv.s.addHeaders <|> h.s.addHeaders)) ∧
    e.errorPages = (l.s.errorPages <|> (sv.s.errorPages <|> h.s.errorPages)) ∧
    e.defaultType = (l.s.defaultType <|> (sv.s.defaultType <|> h.s.defaultType)) ∧
    e.maxBody = (l.s.maxBody <|> (sv.s.maxBody <|> h.s.maxBody)) ∧
    e.sslCert = (l.s.sslCert <|> (sv.s.sslCert <|> h.s.sslCert)) ∧
    e.sslKey = (l.s.sslKey <|> (sv.s.sslKey <|> h.s.sslKey)) ∧
    e.gzip = (l.s.gzip <|> (sv.s.gzip <|> h.s.gzip)) ∧
    e.gzipTypes = (l.s.gzipTypes <|> (sv.s.gzipTypes <|> h.s.gzipTypes)) ∧
    e.gzipMinLength = (l.s.gzipMinLength <|> (sv.s.gzipMinLength <|> h.s.gzipMinLength)) ∧
    e.gzipLevel = (l.s.gzipLevel <|> (sv.s.gzipLevel <|> h.s.gzipLevel)) ∧
    e.gzipVary = (l.s.gzipVary <|> (sv.s.gzipVary <|> h.s.gzipVary)) ∧
    e.authBasic = (l.s.authBasic <|> (sv.s.authBasic <|> h.s.authBasic)) ∧
    e.authUserFile = (l.s.authUserFile <|> (sv.s.authUserFile <|> h.s.authUserFile)) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **`add_header` lists are inherited whole, never merged**: the effective list is exactly the
list of one level (the nearest one that has `add_header`), as in nginx. So a location with one
`add_header` loses the server's security headers, and a location without any keeps them all. -/
theorem effective_addHeaders_whole (h : HttpConf) (sv : Server) (l : Location)
    (x : List (Bytes × Bytes)) (hx : (effective h sv l).addHeaders = some x) :
    l.s.addHeaders = some x ∨ (l.s.addHeaders = none ∧ sv.s.addHeaders = some x) ∨
    (l.s.addHeaders = none ∧ sv.s.addHeaders = none ∧ h.s.addHeaders = some x) :=
  orElse3_some _ _ _ x hx

/-- **`error_page` lists are inherited whole, never merged**, like `add_header`. -/
theorem effective_errorPages_whole (h : HttpConf) (sv : Server) (l : Location)
    (x : List (Nat × Bytes)) (hx : (effective h sv l).errorPages = some x) :
    l.s.errorPages = some x ∨ (l.s.errorPages = none ∧ sv.s.errorPages = some x) ∨
    (l.s.errorPages = none ∧ sv.s.errorPages = none ∧ h.s.errorPages = some x) :=
  orElse3_some _ _ _ x hx

/-! ## 3. Settings directives (`elabSetting`) -/

/-- **`auth_basic X` sets `auth_basic` and nothing else**, once per block: it succeeds exactly
when it has one argument, no block, and the block has not set `auth_basic` yet; the result is
the settings with only `authBasic` changed (`off` = none, anything else = that realm). -/
theorem elabSetting_auth_basic (d : Directive) (s s' : Settings) :
    elabSetting .authBasic d s = .ok s' ↔
      ∃ a, d.args = [a] ∧ d.block = none ∧ s.authBasic = none ∧
        s' = { s with authBasic := some (if a == b!"off" then none else some a) } :=
  elabSetting_auth_iff d s s'

/-- No other settings directive changes `auth_basic`. -/
theorem elabSetting_other_keeps_auth (k : Known) (d : Directive) (s s' : Settings)
    (hk : k ≠ .authBasic) (h : elabSetting k d s = .ok s') : s'.authBasic = s.authBasic :=
  elabSetting_authBasic k d s s' hk h

/-- **Every `add_header` the elaborator keeps is a well-formed, non-framing header**: a token
name, a value of legal field bytes (no CR/LF: no response splitting from the configuration),
and not `Content-Length`, `Transfer-Encoding` or `Connection` (any case). -/
theorem elabSetting_headers_ok (k : Known) (d : Directive) (s s' : Settings)
    (h0 : ∀ e ∈ s.addHeaders.getD [], HeaderOk e) (h : elabSetting k d s = .ok s') :
    ∀ e ∈ s'.addHeaders.getD [], isToken e.1 = true ∧ validValue e.2 = true ∧
      lowerB e.1 ∉ framingHeaders := by
  by_cases hka : k = .addHeader
  · subst hka
    obtain ⟨n, v, hnv, he⟩ := elabSetting_addHeader d _ _ h
    rw [he]
    intro e hmem
    simp only [Option.getD_some, List.mem_append, List.mem_singleton] at hmem
    rcases hmem with hmem | rfl
    · exact h0 e hmem
    · exact headerArgs_ok d n v hnv
  · rw [elabSetting_addHeaders k d _ _ hka h]; exact h0

/-- **Every `error_page` code the elaborator keeps is one an error page can be shown for**
(`errorPageCodeOk`: 300..599, not 304). -/
theorem elabSetting_errorPages_ok (k : Known) (d : Directive) (s s' : Settings)
    (h0 : ∀ p ∈ s.errorPages.getD [], errorPageCodeOk p.1 = true) (h : elabSetting k d s = .ok s') :
    ∀ p ∈ s'.errorPages.getD [], errorPageCodeOk p.1 = true := by
  by_cases hka : k = .errorPage
  · subst hka
    obtain ⟨ps, hps, he⟩ := elabSetting_errorPage d _ _ h
    rw [he]
    intro p hmem
    simp only [Option.getD_some, List.mem_append] at hmem
    rcases hmem with hmem | hmem
    · exact h0 p hmem
    · exact errorPageArgs_ok d ps hps p hmem
  · rw [elabSetting_errorPages k d _ _ hka h]; exact h0

/-! ## 4. Closed world: nothing is silently dropped -/

/-- Access-control and header-rewriting directives of stock nginx that leannginx does not
implement. Accepting any of them silently would leave a hole the operator believes is closed. -/
def securityNames : List Bytes :=
  [b!"allow", b!"deny", b!"satisfy", b!"limit_except", b!"internal", b!"if", b!"rewrite",
   b!"set", b!"ssl_verify_client", b!"ssl_client_certificate", b!"ssl_verify_depth", b!"ssl_crl",
   b!"proxy_set_header", b!"proxy_hide_header", b!"proxy_pass_header", b!"proxy_ssl_verify",
   b!"auth_request", b!"auth_jwt", b!"limit_req", b!"limit_conn", b!"limit_rate",
   b!"valid_referers", b!"secure_link", b!"set_real_ip_from", b!"real_ip_header", b!"add_trailer",
   b!"more_set_headers", b!"more_clear_headers", b!"user", b!"absolute_redirect",
   b!"server_name_in_redirect", b!"include", b!"map", b!"geo", b!"upstream", b!"disable_symlinks"]

/-- **No security-relevant directive is on a no-effect list or implemented under another name**:
none of `securityNames` is in `silentDirectives` or `ignoredDirectives`, and none is a `Known`
directive. -/
theorem securityNames_not_ignored :
    ∀ n ∈ securityNames, n ∉ silentDirectives ∧ n ∉ ignoredDirectives ∧ Known.ofName n = none := by
  decide +kernel

/-- **A security-relevant directive is refused in every block**: `classify` fails on every name of
`securityNames` and of `securityRejected`, whatever the block. -/
theorem classify_security (ctx : Ctx) (d : Directive)
    (hn : d.name ∈ securityNames ∨ d.name ∈ securityRejected.map Prod.fst) :
    ¬ Accepted ctx d := by
  rintro ⟨hsec, hk⟩
  rcases hn with hn | hn
  · obtain ⟨h1, h2, h3⟩ := securityNames_not_ignored _ hn
    rcases hk with ⟨k, hk, _⟩ | ⟨_, _, hl, _⟩
    · rw [h3] at hk; cases hk
    · rcases hl with hl | hl
      · exact h1 hl
      · exact h2 hl
  · have : ∀ n ∈ securityRejected.map Prod.fst, (securityRejected.lookup n).isSome = true := by
      decide +kernel
    have := this _ hn
    rw [hsec] at this; cases this

end LeanNginx.Spec
