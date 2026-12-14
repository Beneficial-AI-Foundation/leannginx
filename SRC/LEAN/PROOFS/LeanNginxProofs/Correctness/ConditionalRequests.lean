import LeanNginxSpec.SPECS_FOR_HUMANS.Correctness.ConditionalRequests
import LeanNginxProofs.SECONDARY_SPECS.ConditionalRequests
/-!
# Proofs: Correctness, Caching and conditional requests

Each primary spec is proved from the proofs of the secondary specs it is made of.
-/

namespace LeanNginxProofs

theorem conditional_requests_follow_rfc_9110 : LeanNginxSpec.conditional_requests_follow_rfc_9110 := by
  unfold LeanNginxSpec.conditional_requests_follow_rfc_9110
  exact ⟨R21_not_modified,
    R37_preconditions,
    R47_rfc_musts,
    R49_dates_and_tags,
    R71_rfc_round3⟩

end LeanNginxProofs
