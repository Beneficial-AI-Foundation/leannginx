import LeanNginxSpec.SPECS_FOR_HUMANS.Correctness.Configuration
import LeanNginxProofs.SECONDARY_SPECS.Configuration
/-!
# Proofs: Correctness, What the configuration means

Each primary spec is proved from the proofs of the secondary specs it is made of.
-/

namespace LeanNginxProofs

theorem the_configuration_means_what_its_text_says : LeanNginxSpec.the_configuration_means_what_its_text_says := by
  unfold LeanNginxSpec.the_configuration_means_what_its_text_says
  exact ⟨R27_config_faithful,
    R46_config_paths⟩

end LeanNginxProofs
