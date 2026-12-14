import LeanNginxSpec.SPECS_FOR_HUMANS.«Privacy & Security».HeaderInjection
import LeanNginxProofs.SECONDARY_SPECS.HeaderInjection
/-!
# Proofs: Privacy & Security, Header lines and log lines

Each primary spec is proved from the proofs of the secondary specs it is made of.
-/

namespace LeanNginxProofs

theorem nothing_can_add_lines_to_a_header : LeanNginxSpec.nothing_can_add_lines_to_a_header := by
  unfold LeanNginxSpec.nothing_can_add_lines_to_a_header
  exact ⟨R2_request_values_inert,
    R18_no_response_splitting,
    R70_field_grammar⟩

theorem error_pages_keep_their_headers_and_log_lines_cannot_be_forged : LeanNginxSpec.error_pages_keep_their_headers_and_log_lines_cannot_be_forged := by
  unfold LeanNginxSpec.error_pages_keep_their_headers_and_log_lines_cannot_be_forged
  exact R32_errors_and_logs

end LeanNginxProofs
