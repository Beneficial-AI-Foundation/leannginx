import LeanNginxSpec.SECONDARY_SPECS.PasswordsAndAccessRules
import LeanNginx.Requirements
/-!
# Proofs of the secondary specs: PasswordsAndAccessRules

Each secondary spec is a requirement of `LeanNginx/Requirements.lean`, stated again in SPECS;
its proof is the requirement theorem (Lean checks that the statements agree).
-/

namespace LeanNginxProofs

theorem R14_file_authorized : LeanNginxSpec.R14_file_authorized :=
  LeanNginx.Requirements.R14_file_authorized

theorem R15_content_authorized : LeanNginxSpec.R15_content_authorized :=
  LeanNginx.Requirements.R15_content_authorized

theorem R16_basic_auth : LeanNginxSpec.R16_basic_auth :=
  LeanNginx.Requirements.R16_basic_auth

theorem R29_end_to_end : LeanNginxSpec.R29_end_to_end :=
  LeanNginx.Requirements.R29_end_to_end

theorem R39_access : LeanNginxSpec.R39_access :=
  LeanNginx.Requirements.R39_access

theorem R42d_shell_inputs : LeanNginxSpec.R42d_shell_inputs :=
  LeanNginx.Requirements.R42d_shell_inputs

theorem R60_auth_cost : LeanNginxSpec.R60_auth_cost :=
  LeanNginx.Requirements.R60_auth_cost

end LeanNginxProofs
