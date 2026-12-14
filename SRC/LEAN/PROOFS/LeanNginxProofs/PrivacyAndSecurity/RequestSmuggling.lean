import LeanNginxSpec.SPECS_FOR_HUMANS.«Privacy & Security».RequestSmuggling
import LeanNginxProofs.SECONDARY_SPECS.RequestSmuggling
/-!
# Proofs: Privacy & Security, Where one request ends and the next begins

Each primary spec is proved from the proofs of the secondary specs it is made of.
-/

namespace LeanNginxProofs

theorem each_request_ends_exactly_where_its_framing_says : LeanNginxSpec.each_request_ends_exactly_where_its_framing_says := by
  unfold LeanNginxSpec.each_request_ends_exactly_where_its_framing_says
  exact ⟨R1_request_head,
    R30_framing,
    R34_chunked_requests,
    R42a_connection_loop⟩

end LeanNginxProofs
