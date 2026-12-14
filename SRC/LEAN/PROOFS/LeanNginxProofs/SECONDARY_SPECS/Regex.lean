import LeanNginxSpec.SECONDARY_SPECS.Regex
import LeanNginx.Requirements
/-!
# Proofs of the secondary specs: Regex

Each secondary spec is a requirement of `LeanNginx/Requirements.lean`, stated again in SPECS;
its proof is the requirement theorem (Lean checks that the statements agree).
-/

namespace LeanNginxProofs

theorem R6_regex_exact : LeanNginxSpec.R6_regex_exact :=
  LeanNginx.Requirements.R6_regex_exact

theorem R68_regex_captures : LeanNginxSpec.R68_regex_captures :=
  LeanNginx.Requirements.R68_regex_captures

end LeanNginxProofs
