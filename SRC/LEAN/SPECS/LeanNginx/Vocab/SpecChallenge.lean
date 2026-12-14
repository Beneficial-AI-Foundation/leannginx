import LeanNginx.Auth
import LeanNginx.Bytes
import LeanNginx.Config
import LeanNginx.Limit
import LeanNginx.Route
import LeanNginx.Serve
/-!
# Vocabulary of `LeanNginx.SpecChallenge`

Definitions the requirements and specs are stated in, moved unchanged from
`SRC/LEAN/PROOFS/LeanNginx/SpecChallenge.lean` (which imports this module and proves
their properties). Definitions only: SPECS imports CODE and nothing from PROOFS.
-/

namespace LeanNginx

/-- A `WWW-Authenticate` field with a `Basic` challenge (RFC 7617 §2) among the fields `ex`. -/
def HasChallenge (ex : List (Bytes × Bytes)) : Prop :=
  ∃ realm, (b!"WWW-Authenticate", b!"Basic realm=\"" ++ realmQuoted realm ++ b!"\"") ∈ ex

/-- A final answer whose status is 401 carries a challenge: an in-memory answer or a listing with
status 401, and an `error_page` file answering a 401. -/
def Final.Challenged : Final → Prop
  | .simple code _ _ ex => code = 401 → HasChallenge ex
  | .file _ _ _ _ err => ∀ ex, err = some (401, ex) → HasChallenge ex
  | .listing _ _ code ex => code = 401 → HasChallenge ex
  | _ => True

/-- A server none of whose `return`s (its own and its locations') answers 401. -/
def RetFree (sv : Server) : Prop :=
  (∀ r, sv.ret = some r → r.1 ≠ 401) ∧ ∀ l ∈ sv.locations, ∀ r, l.ret = some r → r.1 ≠ 401

end LeanNginx
