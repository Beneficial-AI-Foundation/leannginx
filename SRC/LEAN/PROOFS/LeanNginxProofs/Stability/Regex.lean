import LeanNginxSpec.SPECS_FOR_HUMANS.Stability.Regex
import LeanNginxProofs.SECONDARY_SPECS.Regex
/-!
# Proofs: Stability, Regular expressions

Each primary spec is proved from the proofs of the secondary specs it is made of.
-/

namespace LeanNginxProofs

theorem regex_locations_match_without_backtracking : LeanNginxSpec.regex_locations_match_without_backtracking := by
  unfold LeanNginxSpec.regex_locations_match_without_backtracking
  exact ⟨R6_regex_exact,
    R68_regex_captures⟩

end LeanNginxProofs
