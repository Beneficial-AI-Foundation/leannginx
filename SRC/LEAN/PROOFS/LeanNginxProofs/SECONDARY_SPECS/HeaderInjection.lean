import LeanNginxSpec.SECONDARY_SPECS.HeaderInjection
import LeanNginx.Requirements
/-!
# Proofs of the secondary specs: HeaderInjection

Each secondary spec is a requirement of `LeanNginx/Requirements.lean`, stated again in SPECS;
its proof is the requirement theorem (Lean checks that the statements agree).
-/

namespace LeanNginxProofs

theorem R2_request_values_inert : LeanNginxSpec.R2_request_values_inert :=
  LeanNginx.Requirements.R2_request_values_inert

theorem R18_no_response_splitting : LeanNginxSpec.R18_no_response_splitting :=
  LeanNginx.Requirements.R18_no_response_splitting

theorem R32_errors_and_logs : LeanNginxSpec.R32_errors_and_logs :=
  LeanNginx.Requirements.R32_errors_and_logs

theorem R70_field_grammar : LeanNginxSpec.R70_field_grammar :=
  LeanNginx.Requirements.R70_field_grammar

end LeanNginxProofs
