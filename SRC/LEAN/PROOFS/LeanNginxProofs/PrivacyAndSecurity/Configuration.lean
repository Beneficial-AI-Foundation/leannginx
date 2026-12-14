import LeanNginxSpec.SPECS_FOR_HUMANS.«Privacy & Security».Configuration
import LeanNginxProofs.SECONDARY_SPECS.Configuration
/-!
# Proofs: Privacy & Security, What nginx -t accepts

Each primary spec is proved from the proofs of the secondary specs it is made of.
-/

namespace LeanNginxProofs

theorem nginx_t_refuses_what_the_server_would_not_enforce : LeanNginxSpec.nginx_t_refuses_what_the_server_would_not_enforce := by
  unfold LeanNginxSpec.nginx_t_refuses_what_the_server_would_not_enforce
  exact ⟨R28_closed_world,
    R52_refused_forms,
    R54_no_silent_knobs,
    R59_unsupported_refused⟩

end LeanNginxProofs
