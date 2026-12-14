import LeanNginxSpec.SPECS_FOR_HUMANS.«Privacy & Security».FileAccess
import LeanNginxProofs.SECONDARY_SPECS.FileAccess
/-!
# Proofs: Privacy & Security, Which files a request can reach

Each primary spec is proved from the proofs of the secondary specs it is made of.
-/

namespace LeanNginxProofs

theorem served_files_stay_inside_the_location_folder : LeanNginxSpec.served_files_stay_inside_the_location_folder := by
  unfold LeanNginxSpec.served_files_stay_inside_the_location_folder
  exact ⟨R3_path_normalisation,
    R7_no_traversal,
    R13_internal_redirects⟩

theorem files_outside_the_folder_cannot_change_the_answer : LeanNginxSpec.files_outside_the_folder_cannot_change_the_answer := by
  unfold LeanNginxSpec.files_outside_the_folder_cannot_change_the_answer
  exact R8_outside_irrelevant

end LeanNginxProofs
