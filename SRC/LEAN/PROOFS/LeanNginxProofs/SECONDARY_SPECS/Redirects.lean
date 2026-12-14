import LeanNginxSpec.SECONDARY_SPECS.Redirects
import LeanNginx.Requirements
/-!
# Proofs of the secondary specs: Redirects

Each secondary spec is a requirement of `LeanNginx/Requirements.lean`, stated again in SPECS;
its proof is the requirement theorem (Lean checks that the statements agree).
-/

namespace LeanNginxProofs

theorem R25_server_name_from_config : LeanNginxSpec.R25_server_name_from_config :=
  LeanNginx.Requirements.R25_server_name_from_config

theorem R33_redirects : LeanNginxSpec.R33_redirects :=
  LeanNginx.Requirements.R33_redirects

end LeanNginxProofs
