import LeanNginxSpec.SECONDARY_SPECS.Configuration
import LeanNginx.Requirements
/-!
# Proofs of the secondary specs: Configuration

Each secondary spec is a requirement of `LeanNginx/Requirements.lean`, stated again in SPECS;
its proof is the requirement theorem (Lean checks that the statements agree).
-/

namespace LeanNginxProofs

theorem R27_config_faithful : LeanNginxSpec.R27_config_faithful :=
  LeanNginx.Requirements.R27_config_faithful

theorem R28_closed_world : LeanNginxSpec.R28_closed_world :=
  LeanNginx.Requirements.R28_closed_world

theorem R46_config_paths : LeanNginxSpec.R46_config_paths :=
  LeanNginx.Requirements.R46_config_paths

theorem R52_refused_forms : LeanNginxSpec.R52_refused_forms :=
  LeanNginx.Requirements.R52_refused_forms

theorem R54_no_silent_knobs : LeanNginxSpec.R54_no_silent_knobs :=
  LeanNginx.Requirements.R54_no_silent_knobs

theorem R59_unsupported_refused : LeanNginxSpec.R59_unsupported_refused :=
  LeanNginx.Requirements.R59_unsupported_refused

end LeanNginxProofs
