import LeanNginx.Spec
import LeanNginx.Proofs.Config
import LeanNginx.Vocab.SpecConfig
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

/-- **`try_files … =code` takes a literal error status** (400..599, the codes the router can answer with);
no variables. Empty `root`/`alias` are refused. -/
theorem vector_try_files_code_paths :
    elabOk b!"http { server { location / { try_files $uri =404; } } }" = true ∧
    elabOk b!"http { server { location / { try_files $uri =$x; } } }" = false ∧
    elabOk b!"http { server { location / { try_files $uri =200; } } }" = false ∧
    elabOk b!"http { server { location / { try_files $uri =304; } } }" = false ∧
    elabOk b!"http { server { location / { try_files $uri =301; } } }" = false ∧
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
    elabOk b!"http { server { location / { limit_except GET { deny all; } } } }" = false ∧
    elabOk b!"http { server { location / { satisfy any; } } }" = false ∧
    elabOk b!"http { server { location / { proxy_hide_header X-Secret; } } }" = false ∧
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
  rintro ⟨hsec, _, hk⟩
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

/-- **Accepted means: not refused for security, and either implemented and allowed in this block
or a listed no-effect knob without a block.** `classify` succeeds only on such directives, so
every elaborated block is made of them (the theorems below). -/
theorem classify_accepted (ctx : Ctx) (d : Directive) (r : Option Known) (h : classify ctx d = .ok r) :
    Accepted ctx d :=
  (classify_ok ctx d r h).1

/-- **A location body is closed**: if `elabLocation` succeeds, every directive in the block was
accepted in a location (implemented and allowed there, or a no-effect knob); nothing unknown,
misplaced or security-relevant was skipped. -/
theorem elabLocation_closed_world (d : Directive) (l : Location) (h : elabLocation d = .ok l) :
    ∃ body, d.block = some body ∧ ∀ c ∈ body, Accepted .location c :=
  elabLocation_closed d l h

/-- **A location's `auth_basic` is the one written in its block**: the elaborated
`l.s.authBasic` is `authOf body` (the value of the block's `auth_basic` directive, `none` if it
has none). -/
theorem elabLocation_authBasic (d : Directive) (l : Location) (h : elabLocation d = .ok l) :
    ∃ body, d.block = some body ∧ l.s.authBasic = authOf body :=
  elabLocation_auth d l h

/-- **A block that elaborates has at most one `auth_basic`** (a second one is "duplicate"), so
"the" `auth_basic` of a block, `authOf`, is well defined. Holds at every level. -/
theorem fold_auth_at_most_once {σ : Type} (step : σ → Directive → Except String σ) (S : σ → Settings)
    (hs : SettingsStep step S) :
    ∀ (body : List Directive) (x x' : σ), foldBody step x body = .ok x' →
      ((S x).authBasic.isSome → body.countP (·.name == b!"auth_basic") = 0) ∧
      body.countP (·.name == b!"auth_basic") ≤ 1
  | [], _, _, _ => by simp
  | d :: ds, x, x', h => by
    obtain ⟨x1, h1, h2⟩ := (foldBody_cons step x d ds x').mp h
    have ih := fold_auth_at_most_once step S hs ds x1 x' h2
    by_cases hd : d.name = b!"auth_basic"
    · rcases hs x d x1 h1 with ⟨k, hn, hk⟩ | ⟨_, hns⟩
      · have : k = .authBasic := Known.name_inj _ _ (hn.trans (hd.trans authBasic_name.symm))
        subst this
        obtain ⟨a, _, _, hnone, hx1⟩ := (elabSetting_auth_iff d (S x) (S x1)).mp hk
        have h0 := ih.1 (by rw [hx1]; rfl)
        refine ⟨fun hsome => (by simp [hnone] at hsome), ?_⟩
        simp [List.countP_cons, hd, h0]
      · have := hns .authBasic (by rw [hd, ← authBasic_name, Known.ofName_self])
        cases this
    · have hc : (d :: ds).countP (·.name == b!"auth_basic") = ds.countP (·.name == b!"auth_basic") := by
        simp [List.countP_cons, hd]
      rw [hc]
      refine ⟨fun hsome => ih.1 ?_, ih.2⟩
      rcases hs x d x1 h1 with ⟨k, hn, hk⟩ | ⟨he, _⟩
      · have hka : k ≠ .authBasic := by
          intro e; subst e; exact hd (hn.symm.trans authBasic_name)
        rw [elabSetting_authBasic k d _ _ hka hk]; exact hsome
      · rw [he]; exact hsome

/-- **Locations come out one per `location` block, in text order, and none is a duplicate.** If
`elabServer` succeeds, its locations are exactly the elaborations of the body's `location`
directives, position by position (R4's "first matching regex wins" relies on this order), and
no two of them share a `locKey` (same URI in the `=` namespace, or in the prefix/`^~` one). -/
theorem elabServer_locations (d : Directive) (sv : Server) (h : elabServer d = .ok sv) :
    ∃ body, d.block = some body ∧ (∀ c ∈ body, Accepted .server c) ∧
      Forall2 (fun c l => elabLocation c = .ok l) (locDirs body) sv.locations ∧
      (sv.locations.filterMap locKey).Nodup := by
  obtain ⟨body, _, hb, sv0, hf, _, hl⟩ := elabServer_ok d sv h
  obtain ⟨ls, hls, he⟩ := serverFold_locs body {} sv0 hf
  refine ⟨body, hb, fun c hc => (serverBody_closed body _ _ hf c hc).1, ?_, ?_⟩
  · rw [hl, he]; exact hls
  · rw [hl]; exact serverFold_nodup body {} sv0 (by simp) hf

/-- The `auth_basic` a server sets for its locations is the one written in its own block. -/
theorem elabServer_authBasic (d : Directive) (sv : Server) (h : elabServer d = .ok sv) :
    ∃ body, d.block = some body ∧ sv.s.authBasic = authOf body := by
  obtain ⟨body, _, hb, sv0, hf, hs, _⟩ := elabServer_ok d sv h
  refine ⟨body, hb, ?_⟩
  rw [hs, fold_auth _ Server.s serverStep_settings body {} sv0 hf]
  exact orElse_none_left _

/-- **The first `return` of a location wins**, as in nginx (the rewrite phase stops at the first
`return`): the elaborated `l.ret` is `retOf body`, the parsed first `return` of the block. Later
`return`s are still checked (an invalid one fails `nginx -t`) but never used. -/
theorem elabLocation_return_first (d : Directive) (l : Location) (h : elabLocation d = .ok l) :
    ∃ body, d.block = some body ∧ l.ret = retOf body := by
  obtain ⟨body, hb, kind, uri, _, hf⟩ := elabLocation_ok d l h
  refine ⟨body, hb, ?_⟩
  rw [locFold_ret _ body _ l hf]
  exact orElse_none_left _

/-- **The first server-level `return` wins**, likewise. -/
theorem elabServer_return_first (d : Directive) (sv : Server) (h : elabServer d = .ok sv) :
    ∃ body, d.block = some body ∧ sv.ret = retOf body :=
  elabServer_ret d sv h

/-! ## 5. The whole configuration -/

/-- **Faithful elaboration of `auth_basic` (headline).** If `nginx -t` accepts a configuration,
it has exactly one `http` block, its servers are the elaborations of the `server` blocks in text
order, each server's locations are the elaborations of its `location` blocks in text order, and
for every location the effective `auth_basic` (the one `routeAuth` enforces) is the one written
in the location's block, else in the server's block, else in the `http` block. A request that
matches no location (`defaultLocation`) gets the server's, else the http block's. -/
theorem elabConfig_auth_faithful (ds : List Directive) (cfg : Config) (w : List String)
    (h : elabConfig ds = .ok (cfg, w)) :
    ∃ hd hb, httpDirs ds = [hd] ∧ hd.block = some hb ∧
      Forall2 (fun sd sv => ∃ sb, sd.block = some sb ∧
          (effective cfg.http sv defaultLocation).authBasic = (authOf sb <|> authOf hb) ∧
          Forall2 (fun ld l => ∃ lb, ld.block = some lb ∧
              (effective cfg.http sv l).authBasic = (authOf lb <|> (authOf sb <|> authOf hb)))
            (locDirs sb) sv.locations)
        (serverDirs hb) cfg.http.servers := by
  obtain ⟨st, hst, hhttp, rfl, _⟩ := elabConfig_ok ds cfg w h
  rcases mainFold_http ds {} st hst with ⟨e, _, _⟩ | ⟨_, _, hd, hds, hh⟩
  · rw [hhttp] at e; cases e
  obtain ⟨hb, _, hblk, hf⟩ := elabHttp_ok hd _ hh
  have hauth : st.cfg.http.s.authBasic = authOf hb := by
    rw [fold_auth _ HttpConf.s httpStep_settings hb {} _ hf]; exact orElse_none_left _
  obtain ⟨svs, hsvs, he⟩ := httpFold_servers hb {} _ hf
  refine ⟨hd, hb, hds, hblk, ?_⟩
  have he' : st.cfg.http.servers = svs := by rw [he]; rfl
  rw [he']
  refine Forall2.imp ?_ hsvs
  rintro sd sv ⟨sv0, hsv0, hsv⟩
  have hss : sv.s = sv0.s := (congrArg Server.s hsv).trans rfl
  have hsl : sv.locations = sv0.locations := (congrArg Server.locations hsv).trans rfl
  obtain ⟨sb, _, hsb, sv1, hf1, hs1, hl1⟩ := elabServer_ok sd sv0 hsv0
  have hsauth : sv.s.authBasic = authOf sb := by
    rw [hss, hs1, fold_auth _ Server.s serverStep_settings sb {} sv1 hf1]; exact orElse_none_left _
  obtain ⟨ls, hls, hle⟩ := serverFold_locs sb {} sv1 hf1
  refine ⟨sb, hsb, ?_, ?_⟩
  · show (none <|> (sv.s.authBasic <|> st.cfg.http.s.authBasic)) = _
    rw [orElse_none_left, hsauth, hauth]
  · have : sv.locations = ls := by rw [hsl, hl1, hle]; rfl
    rw [this]
    refine Forall2.imp ?_ hls
    intro ld l hl
    obtain ⟨lb, hlb, hlauth⟩ := elabLocation_auth ld l hl
    refine ⟨lb, hlb, ?_⟩
    show (l.s.authBasic <|> (sv.s.authBasic <|> st.cfg.http.s.authBasic)) = _
    rw [hlauth, hsauth, hauth]

/-- **Every response header and error page an accepted configuration can produce is valid.** For
every server and every location of it (or no location: `defaultLocation`), each effective
`add_header` is a token name with a legal value and not a framing header, and each effective
`error_page` code satisfies `errorPageCodeOk`. -/
theorem elabConfig_headers_ok (ds : List Directive) (cfg : Config) (w : List String)
    (h : elabConfig ds = .ok (cfg, w)) :
    ∀ sv ∈ cfg.http.servers, ∀ l, (l ∈ sv.locations ∨ l = defaultLocation) →
      (∀ e ∈ (effective cfg.http sv l).addHeaders.getD [], HeaderOk e) ∧
      (∀ p ∈ (effective cfg.http sv l).errorPages.getD [], errorPageCodeOk p.1 = true) := by
  obtain ⟨st, hst, hhttp, rfl, _⟩ := elabConfig_ok ds cfg w h
  rcases mainFold_http ds {} st hst with ⟨e, _, _⟩ | ⟨_, _, hd, _, hh⟩
  · rw [hhttp] at e; cases e
  obtain ⟨hb, _, _, hf⟩ := elabHttp_ok hd _ hh
  have hH := fold_headers _ HttpConf.s httpStep_settings hb {} _ (by simp) hf
  have hE := fold_errorPages _ HttpConf.s httpStep_settings hb {} _ (by simp) hf
  obtain ⟨svs, hsvs, he⟩ := httpFold_servers hb {} _ hf
  intro sv hsv l hl
  have hsv' : sv ∈ svs := by rw [he] at hsv; simpa using hsv
  obtain ⟨sd, _, sv0, hsv0, hsveq⟩ := Forall2.mem_right hsvs sv hsv'
  have hss : sv.s = sv0.s := (congrArg Server.s hsveq).trans rfl
  have hsl : sv.locations = sv0.locations := (congrArg Server.locations hsveq).trans rfl
  obtain ⟨sb, _, _, sv1, hf1, hs1, hl1⟩ := elabServer_ok sd sv0 hsv0
  have hSH := fold_headers _ Server.s serverStep_settings sb {} sv1 (by simp) hf1
  have hSE := fold_errorPages _ Server.s serverStep_settings sb {} sv1 (by simp) hf1
  rw [← hs1, ← hss] at hSH hSE
  have hL : (∀ e ∈ l.s.addHeaders.getD [], HeaderOk e) ∧
      (∀ p ∈ l.s.errorPages.getD [], errorPageCodeOk p.1 = true) := by
    rcases hl with hl | rfl
    · obtain ⟨ls, hls, hle⟩ := serverFold_locs sb {} sv1 hf1
      rw [hsl, hl1, hle] at hl
      obtain ⟨ld, _, hld⟩ := Forall2.mem_right hls l (by simpa using hl)
      obtain ⟨_, _, _, _, _, hfl⟩ := elabLocation_ok ld l hld
      exact ⟨fold_headers _ Location.s (locStep_settings _) _ _ l (by simp) hfl,
             fold_errorPages _ Location.s (locStep_settings _) _ _ l (by simp) hfl⟩
    · exact ⟨by simp [defaultLocation], by simp [defaultLocation]⟩
  refine ⟨fun e he => ?_, fun p hp => ?_⟩
  · rcases mem_getD_orElse3 _ _ _ e he with h1 | h1 | h1
    · exact hL.1 e h1
    · exact hSH e h1
    · exact hH e h1
  · rcases mem_getD_orElse3 _ _ _ p hp with h1 | h1 | h1
    · exact hL.2 p h1
    · exact hSE p h1
    · exact hE p h1

/-- **Closed world for the whole configuration.** If `nginx -t` accepts a configuration, every
directive at main level, in `events`, in `http`, in every `server` and in every `location` was
accepted in that block (`Accepted`): implemented and allowed there, or a listed no-effect knob.
No unknown, misplaced or security-refused directive survives anywhere. -/
theorem elabConfig_closed_world (ds : List Directive) (cfg : Config) (w : List String)
    (h : elabConfig ds = .ok (cfg, w)) :
    (∀ d ∈ ds, Accepted .main d) ∧
    (∀ d ∈ ds, d.name = b!"events" → ∃ eb, d.block = some eb ∧ ∀ e ∈ eb, Accepted .events e) ∧
    ∃ hd hb, httpDirs ds = [hd] ∧ hd.block = some hb ∧ (∀ c ∈ hb, Accepted .http c) ∧
      ∀ sd ∈ serverDirs hb, ∃ sb, sd.block = some sb ∧ (∀ c ∈ sb, Accepted .server c) ∧
        ∀ ld ∈ locDirs sb, ∃ lb, ld.block = some lb ∧ ∀ c ∈ lb, Accepted .location c := by
  obtain ⟨st, hst, hhttp, rfl, _⟩ := elabConfig_ok ds cfg w h
  refine ⟨fun d hd => ?_, fun d hd hn => ?_, ?_⟩
  · obtain ⟨t, t', ht⟩ := foldBody_each _ ds _ _ hst d hd
    exact (mainStep_ok _ _ _ ht).1
  · obtain ⟨t, t', ht⟩ := foldBody_each _ ds _ _ hst d hd
    obtain ⟨wc, hwc⟩ := (mainStep_ok _ _ _ ht).2.2 hn
    rw [ebind_ok] at hwc
    obtain ⟨eb, heb, hf⟩ := hwc
    refine ⟨eb, ((blockBody_ok d eb).mp heb).2, fun e he => ?_⟩
    obtain ⟨u, u', hu⟩ := foldBody_each _ eb _ _ hf e he
    exact eventsStep_accepted _ _ _ hu
  · rcases mainFold_http ds {} st hst with ⟨e, _, _⟩ | ⟨_, _, hd, hds, hh⟩
    · rw [hhttp] at e; cases e
    obtain ⟨hb, _, hblk, hf⟩ := elabHttp_ok hd _ hh
    refine ⟨hd, hb, hds, hblk, fun c hc => (httpBody_closed hb _ _ hf c hc).1, ?_⟩
    intro sd hsd
    obtain ⟨hmem, hn⟩ := (mem_serverDirs hb sd).mp hsd
    obtain ⟨sv, hsv⟩ := (httpBody_closed hb _ _ hf sd hmem).2 hn
    obtain ⟨sb, _, hsb, sv0, hf0, _, _⟩ := elabServer_ok sd sv hsv
    refine ⟨sb, hsb, fun c hc => (serverBody_closed sb _ _ hf0 c hc).1, ?_⟩
    intro ld hld
    obtain ⟨hlm, hln⟩ := (mem_locDirs sb ld).mp hld
    obtain ⟨l, hl⟩ := (serverBody_closed sb _ _ hf0 ld hlm).2 hln
    exact elabLocation_closed ld l hl

/-- **No access-control directive is ever silently ignored**: a configuration with
`satisfy`, `limit_except`, `if`, `rewrite`, `ssl_verify_client`, `proxy_hide_header`, …
(`securityNames`, `securityRejected`) in any `location` of any `server` of its `http` block is
refused by `nginx -t`. -/
theorem elabConfig_rejects_security_in_location (ds : List Directive) (hd : Directive)
    (hb sb lb : List Directive) (sd ld c : Directive)
    (hhd : hd ∈ ds) (hhn : hd.name = b!"http") (hhb : hd.block = some hb)
    (hsd : sd ∈ hb) (hsn : sd.name = b!"server") (hsb : sd.block = some sb)
    (hld : ld ∈ sb) (hln : ld.name = b!"location") (hlb : ld.block = some lb)
    (hc : c ∈ lb) (hcn : c.name ∈ securityNames ∨ c.name ∈ securityRejected.map Prod.fst) :
    ∀ r, elabConfig ds ≠ .ok r := by
  rintro ⟨cfg, w⟩ h
  obtain ⟨_, _, hd', hb', hds, hblk, _, hall⟩ := elabConfig_closed_world ds cfg w h
  have : hd ∈ httpDirs ds := by simp [httpDirs, hhd, hhn]
  rw [hds, List.mem_singleton] at this
  subst this
  rw [hhb] at hblk; cases hblk
  obtain ⟨sb', hsb', _, hlocs⟩ := hall sd ((mem_serverDirs _ sd).mpr ⟨hsd, hsn⟩)
  rw [hsb] at hsb'; cases hsb'
  obtain ⟨lb', hlb', hacc⟩ := hlocs ld ((mem_locDirs _ ld).mpr ⟨hld, hln⟩)
  rw [hlb] at hlb'; cases hlb'
  exact classify_security .location c hcn (hacc c hc)

/-! ## 6. Lexer and parser round trip -/

/-- **A quoted string decodes to exactly the word that was escaped into it**: `escQ` puts a
backslash before `"` and `\`, and `takeQuoted` undoes exactly that, stopping at the first
unescaped quote (so text after the closing quote is never part of the word). -/
theorem takeQuoted_escaped (w rest : Bytes) : takeQuoted 34 (escQ w ++ 34 :: rest) = some (w, rest) :=
  takeQuoted_escQ rest w

/-- **Lexer round trip**: any token list, rendered with every word quoted and escaped, lexes back
to itself. -/
theorem lex_roundtrip (ts : List Tok) : lex (renderToks ts) = .ok ts :=
  lex_renderToks ts

/-- **Parser round trip**: every directive tree, rendered as configuration text, parses back to
the same tree. The parser loses nothing and invents nothing for well-formed input; with the
elaboration theorems above, what `nginx -t` accepts is what the text says. -/
theorem parseDirectives_roundtrip (ds : List Directive) : parseDirectives (renderConf ds) = .ok ds :=
  parseDirectives_render ds

/-! ## `include` patterns: `*` as glob(3) -/

/-- glob(3)'s meaning of a file-name pattern: `*` stands for any run of bytes (also none), every
other byte for itself. -/
inductive GlobM : Bytes → Bytes → Prop
  | nil : GlobM [] []
  | star (p a b : Bytes) : GlobM p b → GlobM (42 :: p) (a ++ b)
  | lit (c : UInt8) (p n : Bytes) : c ≠ 42 → GlobM p n → GlobM (c :: p) (c :: n)

theorem GlobM.inv_lit {c : UInt8} {p n : Bytes} (hc : c ≠ 42) (h : GlobM (c :: p) n) :
    ∃ n', n = c :: n' ∧ GlobM p n' := by
  generalize hq : c :: p = q at h
  cases h with
  | nil => cases hq
  | star p' a b _ =>
    cases hq
    exact absurd rfl hc
  | lit c' p' n' _ hm =>
    cases hq
    exact ⟨n', rfl, hm⟩

/-- **`include` expands `*` exactly as glob(3).** `globMatch` accepts a file name exactly when the
pattern means it, for any number of `*` (`include auth/*-*.conf` reads every file it names, so an
`auth_basic` or `deny` in one of them is never dropped). -/
theorem globMatch_iff : ∀ (p n : Bytes), globMatch p n = true ↔ GlobM p n
  | [], n => by
    constructor
    · intro h
      simp only [globMatch, List.isEmpty_iff] at h
      subst h; exact .nil
    · intro h
      cases h
      rfl
  | c :: p, n => by
    have ih := globMatch_iff p
    by_cases hc : c = 42
    · subst hc
      simp only [globMatch, List.any_eq_true, List.mem_range]
      constructor
      · rintro ⟨i, _, hi⟩
        have := GlobM.star p (n.take i) (n.drop i) ((ih _).mp hi)
        rwa [List.take_append_drop] at this
      · intro h
        cases h with
        | star _ a b hb =>
          refine ⟨a.length, by simp; omega, ?_⟩
          rw [List.drop_left]
          exact (ih b).mpr hb
        | lit _ _ _ hne _ => exact absurd rfl hne
    · cases n with
      | nil =>
        simp only [globMatch, Bool.false_eq_true, false_iff]
        intro h
        obtain ⟨n', hn', _⟩ := GlobM.inv_lit hc h
        cases hn'
      | cons d n =>
        rw [globMatch.eq_def]
        simp only [hc, Bool.and_eq_true, beq_iff_eq]
        constructor
        · rintro ⟨rfl, h⟩
          exact .lit c p n hc ((ih n).mp h)
        · intro h
          obtain ⟨n', hn', hm⟩ := GlobM.inv_lit hc h
          simp only [List.cons.injEq] at hn'
          obtain ⟨rfl, rfl⟩ := hn'
          exact ⟨rfl, (ih _).mpr hm⟩

/-- **The files an `include` reads.** A name is read exactly when the pattern means it (glob(3)),
except that, as in glob(3) without `GLOB_PERIOD`, a name starting with `.` needs a pattern that
starts with `.`. -/
theorem includeMatch_iff (pat name : Bytes) :
    includeMatch pat name = true ↔
      (name.head? ≠ some 46 ∨ pat.head? = some 46) ∧ GlobM pat name := by
  unfold includeMatch
  rw [Bool.and_eq_true, globMatch_iff]
  simp [bne_iff_ne]

/-- Vectors: two `*` (the re-review's `auth/*-*.conf` and `inc/*.*.conf`), names that do not
match, the leading-dot rule, and patterns `nginx -t` refuses because leannginx would not expand
them as glob(3) does (`?`, `[`, `\`, `*` in a directory name). -/
theorem vector_include_glob :
    includeMatch b!"*-*.conf" b!"basic-auth.conf" = true ∧
    includeMatch b!"*-*.conf" b!"basic.conf" = false ∧
    includeMatch b!"*.*.conf" b!"a.vault.conf" = true ∧
    includeMatch b!"*.conf" b!"x.conf.bak" = false ∧
    includeMatch b!"*" b!"" = true ∧
    includeMatch b!"*.conf" b!".hidden.conf" = false ∧
    includeMatch b!".*.conf" b!".hidden.conf" = true ∧
    includePatternOk b!"/etc/nginx/auth/*-*.conf" = true ∧
    includePatternOk b!"conf.d/*/x.conf" = false ∧
    includePatternOk b!"a?.conf" = false ∧
    includePatternOk b!"[ab].conf" = false ∧
    includePatternOk b!"a\\*.conf" = false := by
  decide +kernel

end LeanNginx.Spec
