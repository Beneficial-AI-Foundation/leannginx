import LeanNginxSpec.SPECS_FOR_HUMANS.«Privacy & Security».PasswordsAndAccessRules
import LeanNginxProofs.SECONDARY_SPECS.PasswordsAndAccessRules
/-!
# Proofs: Privacy & Security, Passwords and allow/deny rules

Each primary spec is proved from the proofs of the secondary specs it is made of.
-/

namespace LeanNginxProofs

theorem protected_content_needs_the_password : LeanNginxSpec.protected_content_needs_the_password := by
  unfold LeanNginxSpec.protected_content_needs_the_password
  exact ⟨R14_file_authorized,
    R29_end_to_end⟩

theorem regex_locations_cannot_quietly_skip_a_protected_prefix : LeanNginxSpec.regex_locations_cannot_quietly_skip_a_protected_prefix := by
  unfold LeanNginxSpec.regex_locations_cannot_quietly_skip_a_protected_prefix
  exact R15_content_authorized

theorem passwords_are_checked_as_nginx_does_with_the_same_work_for_every_user : LeanNginxSpec.passwords_are_checked_as_nginx_does_with_the_same_work_for_every_user := by
  unfold LeanNginxSpec.passwords_are_checked_as_nginx_does_with_the_same_work_for_every_user
  exact ⟨R16_basic_auth,
    R60_auth_cost⟩

theorem allow_and_deny_check_the_connection_address : LeanNginxSpec.allow_and_deny_check_the_connection_address := by
  unfold LeanNginxSpec.allow_and_deny_check_the_connection_address
  exact ⟨R39_access,
    R42d_shell_inputs⟩

end LeanNginxProofs
