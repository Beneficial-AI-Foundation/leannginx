import SPEC.LeanNginxSpec.Vocabulary

/-!
# Security: Refused directives

Refused directives: the configuration check refuses what the server would not enforce, instead of
silently ignoring it.
-/

set_option linter.unusedVariables false

namespace LeanNginxSpec
open LeanNginx LeanNginx.Proofs
open LeanNginx.Spec (securityNames)

/--PRIMARY SPEC
If the configuration check accepts a configuration, every directive in it, at every level, is
implemented and allowed where it stands, or is a listed directive that has no effect. The access-
control and header-rewriting directives of nginx that are not implemented (such as allow, deny, if,
rewrite, proxy_set_header) are on no no-effect list, are refused everywhere, and a configuration
with one in any location is refused. Every effective add_header has a valid name and value and is
never Content-Length, Transfer-Encoding or Connection, and every error_page code is one an error
page can be shown for.

**R28. Closed world: `nginx -t` refuses what the server would not enforce.** If `nginx -t`
accepts a configuration, every directive in it (at main level, in `events`, `http`, every
`server` and every `location`) is accepted where it stands: implemented and allowed there, or a
listed no-effect knob (`worker_processes`, `sendfile`, …). No unknown or misplaced directive is
skipped. The access-control and header-rewriting directives of stock nginx that are not
implemented (`allow`, `deny`, `satisfy`, `limit_except`, `if`, `rewrite`, `ssl_verify_client`,
`auth_request`, `proxy_set_header`, …) are on no no-effect list, are refused in every
block, and a configuration with one in any location is refused: an operator who writes
`deny all;` never gets a server that silently lets everyone in. Every effective `add_header` is a
token name with a legal value and never a framing field (`Content-Length`, `Transfer-Encoding`,
`Connection`), and every `error_page` code is one an error page can be shown for.
Source: CWE-1188 (insecure default), CWE-284; nginx `nginx -t`. -/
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
        (∀ p ∈ (effective cfg.http sv l).errorPages.getD [], errorPageCodeOk p.1 = true))

end LeanNginxSpec
