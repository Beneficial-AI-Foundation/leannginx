import SPEC.LeanNginxSpec.Vocabulary

/-!
# Security: Error answers and logs

Error answers and logs: error pages keep the headers of the error, and log lines cannot be forged.
-/

set_option linter.unusedVariables false

namespace LeanNginxSpec
open LeanNginx LeanNginx.Proofs

/--PRIMARY SPEC
Every 405 answer the server sends carries 'Allow: GET, HEAD', also when an error page or listing
answers it, and an error page file sent for an error carries that error's own headers, taken from
the settings of a location of the chosen server. In the logs every request byte is written as
printable ASCII without double quotes, each access-log line is exactly one line, and the redirect-
loop error message is one printable line.

**R32. Error answers keep their headers, and logs cannot be forged.** Every 405 the server
sends carries `Allow: GET, HEAD`, also when an `error_page` answers it with a listing or a page;
an `error_page` file sent for an error carries that error's own headers from the location that
raised it (`WWW-Authenticate` for a 401 from `auth_basic`, `Allow` for a 405), as nginx does. In
the logs, every request byte is escaped to printable ASCII without `"`, so an access-log line is
exactly one line whatever the request line, `Referer` and `User-Agent` carry, and the
redirection-cycle error message is one printable line.
Source: RFC 9110 §11.6.1, §15.5.2, §15.5.6; nginx `error_page`, `log_format escape=default`;
CWE-117. -/
def R32_errors_and_logs : Prop :=
  ∀ (h : HttpConf) (port : Nat) (req : Request) (vars : Server → Vars)
    (users : Bytes → List (Bytes × Bytes)) (o : Bytes → Option Kind),
    (∀ ct body ex, (serveRequest h port req vars users).run o = .simple 405 ct body ex →
      (b!"Allow", b!"GET, HEAD") ∈ ex) ∧
    (∀ dir uri ex, (serveRequest h port req vars users).run o = .listing dir uri 405 ex →
      (b!"Allow", b!"GET, HEAD") ∈ ex) ∧
    (∀ p size mtime eff code ex,
      (serveRequest h port req vars users).run o = .file p size mtime eff (some (code, ex)) →
      ∃ sv, ∃ np : NPath, selectServer h.servers port req.host = some sv ∧
        ex = errorExtraHeaders
          (effective h sv ((selectLocation sv.locations np.uri).getD defaultLocation)) code) ∧
    (∀ b, ∀ c ∈ logEscape b, 32 ≤ c ∧ c < 127 ∧ c ≠ 34) ∧
    (∀ peer time reqLine status sent referer ua,
      (accessLine peer time reqLine status sent referer ua).count 10 = 1 ∧
      (accessLine peer time reqLine status sent referer ua).getLast? = some 10) ∧
    (∀ uri, ∀ c ∈ cycleLogLine uri, 32 ≤ c ∧ c < 127)

end LeanNginxSpec
