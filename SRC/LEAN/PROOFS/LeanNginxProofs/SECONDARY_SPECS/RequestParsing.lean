import LeanNginxSpec.SECONDARY_SPECS.RequestParsing
import LeanNginx.Requirements
/-!
# Proofs of the secondary specs: RequestParsing

Each secondary spec is a requirement of `LeanNginx/Requirements.lean`, stated again in SPECS;
its proof is the requirement theorem (Lean checks that the statements agree).
-/

namespace LeanNginxProofs

theorem R40a_request_targets : LeanNginxSpec.R40a_request_targets :=
  LeanNginx.Requirements.R40a_request_targets

theorem R40b_received_fields : LeanNginxSpec.R40b_received_fields :=
  LeanNginx.Requirements.R40b_received_fields

theorem R61_ignored_fields : LeanNginxSpec.R61_ignored_fields :=
  LeanNginx.Requirements.R61_ignored_fields

end LeanNginxProofs
