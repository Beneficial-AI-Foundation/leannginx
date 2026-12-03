import SPEC.LeanNginxSpec.Vocabulary

/-!
# Correctness: Configuration

Configuration: an accepted `nginx.conf` means what its text says.
-/

set_option linter.unusedVariables false

namespace LeanNginxSpec
open LeanNginx LeanNginx.Proofs

/--PRIMARY SPEC
If the configuration check accepts a configuration, it has exactly one http block; its servers are
the server blocks and each server's locations are its location blocks, in the order written; and
the password setting (auth_basic) that guards a location is the one written in that location's
block, else in its server's block, else in the http block. A block has at most one auth_basic, a
server has no two locations nginx would treat as duplicates, and quoted strings decode as in nginx:
any text written with its double quotes and backslashes escaped reads back exactly, and a fixed
example checks that other backslashes are kept.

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
Source: nginx documentation, `auth_basic`, `location`; nginx `src/core/ngx_conf_file.c`.
primary-spec -/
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

end LeanNginxSpec
