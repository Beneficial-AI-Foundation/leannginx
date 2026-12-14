import LeanNginxSpec.SECONDARY_SPECS.Locations
import LeanNginx.Requirements
/-!
# Proofs of the secondary specs: Locations

Each secondary spec is a requirement of `LeanNginx/Requirements.lean`, stated again in SPECS;
its proof is the requirement theorem (Lean checks that the statements agree).
-/

namespace LeanNginxProofs

theorem R4_location_order : LeanNginxSpec.R4_location_order :=
  LeanNginx.Requirements.R4_location_order

theorem R5_exact_location_wins : LeanNginxSpec.R5_exact_location_wins :=
  LeanNginx.Requirements.R5_exact_location_wins

end LeanNginxProofs
