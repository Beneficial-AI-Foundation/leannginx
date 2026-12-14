import LeanNginxSpec.SECONDARY_SPECS.GzipRoundTrip
import LeanNginx.Requirements
/-!
# Proofs of the secondary specs: GzipRoundTrip

Each secondary spec is a requirement of `LeanNginx/Requirements.lean`, stated again in SPECS;
its proof is the requirement theorem (Lean checks that the statements agree).
-/

namespace LeanNginxProofs

theorem R22_gzip : LeanNginxSpec.R22_gzip :=
  LeanNginx.Requirements.R22_gzip

end LeanNginxProofs
