import LeanNginxSpec.SECONDARY_SPECS.FileAccess
import LeanNginx.Requirements
/-!
# Proofs of the secondary specs: FileAccess

Each secondary spec is a requirement of `LeanNginx/Requirements.lean`, stated again in SPECS;
its proof is the requirement theorem (Lean checks that the statements agree).
-/

namespace LeanNginxProofs

theorem R3_path_normalisation : LeanNginxSpec.R3_path_normalisation :=
  LeanNginx.Requirements.R3_path_normalisation

theorem R7_no_traversal : LeanNginxSpec.R7_no_traversal :=
  LeanNginx.Requirements.R7_no_traversal

theorem R8_outside_irrelevant : LeanNginxSpec.R8_outside_irrelevant :=
  LeanNginx.Requirements.R8_outside_irrelevant

theorem R13_internal_redirects : LeanNginxSpec.R13_internal_redirects :=
  LeanNginx.Requirements.R13_internal_redirects

end LeanNginxProofs
