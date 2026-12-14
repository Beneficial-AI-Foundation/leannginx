import LeanNginxSpec.SPECS_FOR_HUMANS.Correctness.RequestParsing
import LeanNginxProofs.SECONDARY_SPECS.RequestParsing
/-!
# Proofs: Correctness, Reading requests

Each primary spec is proved from the proofs of the secondary specs it is made of.
-/

namespace LeanNginxProofs

theorem requests_are_read_as_http_1_1_says : LeanNginxSpec.requests_are_read_as_http_1_1_says := by
  unfold LeanNginxSpec.requests_are_read_as_http_1_1_says
  exact ⟨R40a_request_targets,
    R40b_received_fields,
    R61_ignored_fields⟩

end LeanNginxProofs
