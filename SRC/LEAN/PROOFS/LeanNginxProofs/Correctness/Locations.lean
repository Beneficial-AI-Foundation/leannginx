import LeanNginxSpec.SPECS_FOR_HUMANS.Correctness.Locations
import LeanNginxProofs.SECONDARY_SPECS.Locations
/-!
# Proofs: Correctness, Choosing the location

Each primary spec is proved from the proofs of the secondary specs it is made of.
-/

namespace LeanNginxProofs

theorem the_location_is_chosen_as_nginx_documents : LeanNginxSpec.the_location_is_chosen_as_nginx_documents := by
  unfold LeanNginxSpec.the_location_is_chosen_as_nginx_documents
  exact ⟨R4_location_order,
    R5_exact_location_wins⟩

end LeanNginxProofs
