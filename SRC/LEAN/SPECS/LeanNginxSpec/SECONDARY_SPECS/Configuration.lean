import LeanNginxSpec.Vocabulary
/-!
# Secondary specs: Configuration

The requirements these primary specs are made of, each stated in full as a `def … : Prop`
with its requirement text (sentence, details, source). The statements are those of
`SRC/LEAN/PROOFS/LeanNginx/Requirements.lean`; the proof of each spec, under the same name in
`SRC/LEAN/PROOFS/LeanNginxProofs/SECONDARY_SPECS/Configuration.lean`, is that theorem, so Lean checks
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
**R27. The configuration means what its text says.** If `nginx -t` accepts a configuration,
it has exactly one `http` block; its servers are the `server` blocks, in text order; each server's
locations are its `location` blocks, in text order (R4's "first matching regex" is the first in
the file); and the `auth_basic` that guards a location is the one written in that location's
block, else in its server's block, else in the `http` block (also for a request that matches no
location). A block has at most one `auth_basic`, and a server has no two locations nginx would
call duplicates (a second `location /a` used to shadow the first one's `auth_basic`). Quoted
strings decode as in nginx: `\"` and `\\` (and `\'`, `\n`, `\t`, `\r`) are escapes and any other
backslash is kept (`"^/admin/\d+"` used to lose its backslash, so the guarded regex location
never matched: fail-open).
R46 states the same for the location heads, `root`, `alias` and `auth_basic_user_file`, and for
the configuration the server runs after the `-p` prefix is applied.
Source: nginx documentation, `auth_basic`, `location`; nginx `src/core/ngx_conf_file.c`.
-/
def R27_config_faithful : Prop :=
    (∀ ds cfg w, elabConfig ds = .ok (cfg, w) →
      ∃ hd hb, httpDirs ds = [hd] ∧ hd.block = some hb ∧
        Forall2 (fun sd sv => ∃ sb, sd.block = some sb ∧
            (effective cfg.http sv defaultLocation).authBasic = (authOf sb <|> authOf hb) ∧
            Forall2 (fun ld l => ∃ lb, ld.block = some lb ∧
                (effective cfg.http sv l).authBasic = (authOf lb <|> (authOf sb <|> authOf hb)))
              (locDirs sb) sv.locations)
          (serverDirs hb) cfg.http.servers) ∧
    (∀ d sv, elabServer d = .ok sv → ∃ body, d.block = some body ∧
      Forall2 (fun c l => elabLocation c = .ok l) (locDirs body) sv.locations ∧
      (sv.locations.filterMap locKey).Nodup ∧ body.countP (·.name == b!"auth_basic") ≤ 1) ∧
    (∀ d l, elabLocation d = .ok l → ∃ body, d.block = some body ∧
      body.countP (·.name == b!"auth_basic") ≤ 1) ∧
    (∀ w rest : Bytes, takeQuoted 34 (escQ w ++ 34 :: rest) = some (w, rest)) ∧
    lex b!"\"\\d\" '\\'' \"a\\\"b\\n\" \"\\\\\" \"\\.\"" =
      .ok [.word b!"\\d", .word b!"'", .word b!"a\"b\n", .word b!"\\", .word b!"\\."]

/--SECONDARY SPEC
**R28. Closed world: `nginx -t` refuses what the server would not enforce.** If `nginx -t`
accepts a configuration, every directive in it (at main level, in `events`, `http`, every
`server` and every `location`) is accepted where it stands: implemented and allowed there, or a
listed no-effect knob (`worker_processes`, `sendfile`, and the timeout knobs, whose built-in 60 s
limits apply instead, …). No unknown or misplaced directive is skipped. Its arguments pass
`argsError` (part of `Accepted`): in `return` and `try_files` only variables routing knows
(`Spec.lookup_isSome_iff`; regex captures `$1` … `$9` are known, R68, unknown names are refused), in
directives used as written (`alias`, `root`, `index`, `error_page`, `add_header`, …) no variable at
all (`proxy_pass` takes regex captures only, in a regex location), an absolute `index` name only as the last one and only a path that normalises, and a `return` redirect only with a safe host (R33)
(`Spec.argsError_expanding`, `Spec.argsError_literal`). The access-control and header-rewriting directives of stock nginx that are not
implemented (`satisfy`, `limit_except`, `if`, `rewrite`, `ssl_verify_client`, `set_real_ip_from`,
`auth_request`, `proxy_hide_header`, …) are on no no-effect list, are refused in every
block, and a configuration with one in any location is refused: an operator who writes
`satisfy any;` never gets a server that silently ignores it (`allow`/`deny` themselves are
implemented, R39). Every effective `add_header` is a
token name with a legal value and never a framing field (`Content-Length`, `Transfer-Encoding`,
`Connection`), and every `error_page` code is one an error page can be shown for. A `listen`
address must be an IP address, `*` or `localhost` (a host name could be neither bound nor
matched against the connection's address, R24; pinned by a vector, not proved for all texts), and a redirect that uses `$server_name` in a
server without a name is refused (R33).
Source: CWE-1188 (insecure default), CWE-284; nginx `nginx -t`.
-/
def R28_closed_world : Prop :=
    (∀ ds cfg w, elabConfig ds = .ok (cfg, w) →
      (∀ d ∈ ds, Accepted .main d) ∧
      (∀ d ∈ ds, d.name = b!"events" → ∃ eb, d.block = some eb ∧ ∀ e ∈ eb, Accepted .events e) ∧
      ∃ hd hb, httpDirs ds = [hd] ∧ hd.block = some hb ∧ (∀ c ∈ hb, Accepted .http c) ∧
        ∀ sd ∈ serverDirs hb, ∃ sb, sd.block = some sb ∧ (∀ c ∈ sb, Accepted .server c) ∧
          ∀ ld ∈ locDirs sb, ∃ lb, ld.block = some lb ∧ ∀ c ∈ lb, Accepted .location c) ∧
    (∀ n ∈ securityNames, n ∉ silentDirectives ∧ n ∉ ignoredDirectives ∧ Known.ofName n = none) ∧
    (∀ ctx d, (d.name ∈ securityNames ∨ d.name ∈ securityRejected.map Prod.fst) →
      ¬ Accepted ctx d) ∧
    (∀ (ds : List Directive) (hd : Directive) (hb sb lb : List Directive) (sd ld c : Directive),
      hd ∈ ds → hd.name = b!"http" → hd.block = some hb →
      sd ∈ hb → sd.name = b!"server" → sd.block = some sb →
      ld ∈ sb → ld.name = b!"location" → ld.block = some lb →
      c ∈ lb → (c.name ∈ securityNames ∨ c.name ∈ securityRejected.map Prod.fst) →
      ∀ r, elabConfig ds ≠ .ok r) ∧
    (∀ ds cfg w, elabConfig ds = .ok (cfg, w) →
      ∀ sv ∈ cfg.http.servers, ∀ l, (l ∈ sv.locations ∨ l = defaultLocation) →
        (∀ e ∈ (effective cfg.http sv l).addHeaders.getD [],
          isToken e.1 = true ∧ validValue e.2 = true ∧ lowerB e.1 ∉ framingHeaders) ∧
        (∀ p ∈ (effective cfg.http sv l).errorPages.getD [], errorPageCodeOk p.1 = true)) ∧
    (parseListen [b!"admin.internal:8080"]).toOption.isNone = true

/--SECONDARY SPEC
**R46. `root`, `alias`, the user file and the location heads are what the text says, after
the `-p` prefix.** If `nginx -t` accepts a configuration, then in the configuration the server
runs (`absolutize pfx`, with `pfx` the `-p` prefix): the servers and their locations are the
`server` and `location` blocks, in text order; each location's modifier and URI are its head as
the nginx documentation describes it (`LocHeadText`: none = prefix, `=` exact, `^~` prefix that
stops the regex search, `~`/`~*` regex); its `alias` is the one written in its block, resolved
against the prefix (`resolveIn`: an absolute path is kept, any other is `pfx/path`); its
effective `root` is the one written nearest (location, else server, else `http`; `html` when none
is) resolved the same way; its `auth_basic_user_file` and `auth_basic` are the ones written
nearest, as text (the shell reads the user file `resolveIn confDir file`, R42d). The deployed
hackme.click configuration, elaborated and run with `-p /srv/hackme`, has exactly the locations,
realms, user files, roots and alias its text shows (`vector_hackme_config`).
Trusted: that the shell computes the prefix from `-p` and the working directory (`Main.main`,
`absPath`), expands `include` (R27's file IO), and reads the user files.
Source: nginx documentation, `location`, `root`, `alias`, `auth_basic_user_file`, command-line
`-p`; CWE-284.
-/
def R46_config_paths : Prop :=
  ∀ (pfx : Bytes),
    (∀ ds cfg w, elabConfig ds = .ok (cfg, w) →
      ∃ hd hb, httpDirs ds = [hd] ∧ hd.block = some hb ∧
        Forall2 (fun sd sv => ∃ sb, sd.block = some sb ∧
            (effective (absolutize pfx cfg).http sv defaultLocation).root =
              some (resolveIn pfx ((argOf b!"root" sb <|> argOf b!"root" hb).getD defaultRoot)) ∧
            (effective (absolutize pfx cfg).http sv defaultLocation).authUserFile =
              (argOf b!"auth_basic_user_file" sb <|> argOf b!"auth_basic_user_file" hb) ∧
            (effective (absolutize pfx cfg).http sv defaultLocation).authBasic =
              (authOf sb <|> authOf hb) ∧
            Forall2 (fun ld l => ∃ lb, ld.block = some lb ∧ LocHeadText ld.args l.kind l.uri ∧
                (effective (absolutize pfx cfg).http sv l).root = some (resolveIn pfx
                  ((argOf b!"root" lb <|> (argOf b!"root" sb <|> argOf b!"root" hb)).getD
                    defaultRoot)) ∧
                (effective (absolutize pfx cfg).http sv l).authUserFile =
                  (argOf b!"auth_basic_user_file" lb <|>
                    (argOf b!"auth_basic_user_file" sb <|> argOf b!"auth_basic_user_file" hb)) ∧
                (effective (absolutize pfx cfg).http sv l).authBasic =
                  (authOf lb <|> (authOf sb <|> authOf hb)) ∧
                l.alias = (resolveIn pfx ·) <$> argOf b!"alias" lb)
              (locDirs sb) sv.locations)
          (serverDirs hb) (absolutize pfx cfg).http.servers) ∧
    (∀ dir p : Bytes, (p.head? = some 47 → resolveIn dir p = p) ∧
      (p.head? ≠ some 47 → resolveIn dir p = dir ++ [47] ++ p)) ∧
    (cfgOf hackmeConf).map (serverView b!"/srv/hackme") =
      some [⟨[b!"hackme.click"], [(80, false), (443, true)], none,
              [⟨b!"=", b!"/", none, none, some b!"/srv/hackme/html", none⟩,
               ⟨b!"^~", b!"/vault/", some (some b!"vault"), some b!"htpasswd-vault",
                 some b!"/srv/hackme/html", none⟩,
               ⟨b!"^~", b!"/staff/", some (some b!"staff"), some b!"htpasswd-staff",
                 some b!"/srv/hackme/html", none⟩,
               ⟨b!"", b!"/files/", none, none, some b!"/srv/hackme/html", none⟩,
               ⟨b!"", b!"/docs/", none, none, some b!"/srv/hackme/html", some b!"/srv/hackme/docs/"⟩,
               ⟨b!"~", b!"\\.(png|svg|ico)$", none, none, some b!"/srv/hackme/html", none⟩,
               ⟨b!"=", b!"/health", none, none, some b!"/srv/hackme/html", none⟩,
               ⟨b!"", b!"/.well-known/acme-challenge/", none, none, some b!"/srv/hackme/html", none⟩]⟩,
            ⟨[b!"other.hackme.click"], [(80, false), (443, true)], some (404, none), []⟩]

/--SECONDARY SPEC
**R52. What a common nginx configuration needs but leannginx does not implement is refused by
`nginx -t`.** A named location (`location @name`) is refused with an explanation, never accepted
and ignored (R28's closed world: a location form not implemented is an error). The statement
covers named locations; that nested locations, regex server names and `error_page … =code` are
refused in every configuration is R59; `limit_req`/`limit_conn` are implemented (R55–R57). Multipart ranges,
the HTTP/1.1 upstream and the compatibility items above are implemented (R48–R51).
Source: nginx `location`, `server_name`.
-/
def R52_refused_forms : Prop :=
    locHead [b!"@name"] = .error "named locations (@name) are not supported"

/--SECONDARY SPEC
**R54. `nginx -t` warns about every directive it accepts without effect.** If `nginx -t`
accepts a configuration, every directive of `ignoredDirectives` in it (main level, `http`, every
`server`, every `location`) gets its warning (`ignoredWarning`). The limits leannginx does not
take from the configuration (`keepalive_requests`, `client_header_timeout`, the body, send and
proxy timeouts) and the TLS knobs (`ssl_protocols`, `ssl_ciphers`, …) are among them; the only
directives accepted silently are process-model and buffer knobs (`silentDirectives`, listed).
Source: CWE-1188; nginx `nginx -t`.
-/
def R54_no_silent_knobs : Prop :=
    (∀ ds cfg w, elabConfig ds = .ok (cfg, w) →
      (∀ d ∈ ds, d.name ∈ ignoredDirectives → ignoredWarning d.name ∈ w) ∧
      (∀ hd ∈ ds, hd.name = b!"http" → ∀ hb, hd.block = some hb →
        (∀ c ∈ hb, c.name ∈ ignoredDirectives → ignoredWarning c.name ∈ w) ∧
        ∀ sd ∈ hb, sd.name = b!"server" → ∀ sb, sd.block = some sb →
          (∀ c ∈ sb, c.name ∈ ignoredDirectives → ignoredWarning c.name ∈ w) ∧
          ∀ ld ∈ sb, ld.name = b!"location" → ∀ lb, ld.block = some lb →
            ∀ c ∈ lb, c.name ∈ ignoredDirectives → ignoredWarning c.name ∈ w)) ∧
    silentDirectives = [b!"pid", b!"sendfile", b!"tcp_nopush", b!"tcp_nodelay",
      b!"types_hash_max_size", b!"types_hash_bucket_size", b!"server_names_hash_bucket_size",
      b!"server_names_hash_max_size", b!"worker_rlimit_nofile", b!"client_body_buffer_size",
      b!"reset_timedout_connection", b!"open_file_cache", b!"ssl_buffer_size"] ∧
    (∀ n ∈ [b!"keepalive_requests", b!"client_header_timeout", b!"client_body_timeout",
        b!"send_timeout", b!"proxy_read_timeout", b!"proxy_connect_timeout", b!"proxy_send_timeout",
        b!"ssl_protocols", b!"ssl_ciphers", b!"ssl_prefer_server_ciphers", b!"ssl_session_tickets",
        b!"http2"], n ∈ ignoredDirectives)

/--SECONDARY SPEC
**R59. Nested locations, regex server names and `error_page … =code` are refused in every
configuration.** leannginx implements none of them, so `nginx -t` refuses them wherever they
stand instead of accepting a configuration that would behave differently: for every
configuration it accepts, no directive of `http`, of a `server` or of a `location` is a regex
`server_name` (`~…`) or an `error_page` with `=code`, and no directive of a location is a
`location`.
Source: nginx `location`, `server_name`, `error_page`; CWE-1188.
-/
def R59_unsupported_refused : Prop :=
    ∀ ds cfg w, elabConfig ds = .ok (cfg, w) →
      ∃ hd hb, httpDirs ds = [hd] ∧ hd.block = some hb ∧ (∀ c ∈ hb, ¬ Unsupported c) ∧
        ∀ sd ∈ serverDirs hb, ∃ sb, sd.block = some sb ∧ (∀ c ∈ sb, ¬ Unsupported c) ∧
          ∀ ld ∈ locDirs sb, ∃ lb, ld.block = some lb ∧
            ∀ c ∈ lb, ¬ Unsupported c ∧ c.name ≠ b!"location"

end LeanNginxSpec
