import LeanNginxSpec.SPECS_FOR_HUMANS.«Privacy & Security».Redirects
import LeanNginxProofs.SECONDARY_SPECS.Redirects
/-!
# Proofs: Privacy & Security, Where redirects can send a visitor

Each primary spec is proved from the proofs of the secondary specs it is made of.
-/

namespace LeanNginxProofs

theorem redirects_stay_on_this_site_unless_configured : LeanNginxSpec.redirects_stay_on_this_site_unless_configured := by
  unfold LeanNginxSpec.redirects_stay_on_this_site_unless_configured
  exact ⟨R25_server_name_from_config,
    R33_redirects⟩

end LeanNginxProofs
