import SPEC.LeanNginxSpec.SPECS_FOR_HUMANS.Stability.Bounds
import PROOF.LeanNginx.SpecConfig
import PROOF.LeanNginx.SpecCore
import PROOF.LeanNginx.SpecServe
import PROOF.LeanNginx.SpecAuthRegex

/-!
# Proofs: Stability, Bounds

One theorem per spec of `SPECS_FOR_HUMANS/Stability/Bounds.lean`, with the spec's name and typed by
it. Each proof cites theorems of the specification suites (`PROOF/LeanNginx/Spec*.lean`).
-/

namespace LeanNginxProofs
open LeanNginx LeanNginx.Proofs

/-- Proof of the spec `LeanNginxSpec.R20_ranges_in_file`. -/
theorem R20_ranges_in_file : LeanNginxSpec.R20_ranges_in_file := by
  unfold LeanNginxSpec.R20_ranges_in_file
  intro req mime size mtime
  exact
    ⟨fun off len h => Spec.fileResponse_body_in_file req mime size mtime off len h,
      fun hs => Spec.fileResponse_partial req mime size mtime hs⟩

end LeanNginxProofs
