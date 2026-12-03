import SPEC.LeanNginxSpec.SPECS_FOR_HUMANS.Correctness.Locations
import PROOF.LeanNginx.SpecConfig
import PROOF.LeanNginx.SpecCore
import PROOF.LeanNginx.SpecServe
import PROOF.LeanNginx.SpecAuthRegex

/-!
# Proofs: Correctness, Locations

One theorem per spec of `SPECS_FOR_HUMANS/Correctness/Locations.lean`, with the spec's name and typed by
it. Each proof cites theorems of the specification suites (`PROOF/LeanNginx/Spec*.lean`).
-/

namespace LeanNginxProofs
open LeanNginx LeanNginx.Proofs

/-- Proof of the spec `LeanNginxSpec.R4_location_order`. -/
theorem R4_location_order : LeanNginxSpec.R4_location_order := by
  unfold LeanNginxSpec.R4_location_order
  intro locs uri
  exact
    ⟨fun l h => ⟨(Spec.selectLocation_sound locs uri l h).1, (Spec.selectLocation_sound locs uri l h).2,
      Spec.selectLocation_longest locs uri l h, fun re hk => Spec.selectLocation_regex locs uri l re h hk,
      Spec.selectLocation_prefix_no_regex locs uri l h⟩,
     fun p hp hk hm hex hmax => Spec.selectLocation_noRegex_wins locs uri p hex hp hk hm hmax⟩

/-- Proof of the spec `LeanNginxSpec.R5_exact_location_wins`. -/
theorem R5_exact_location_wins : LeanNginxSpec.R5_exact_location_wins := by
  unfold LeanNginxSpec.R5_exact_location_wins
  intro locs uri he
  exact
    Spec.selectLocation_exact locs uri he

/-- Proof of the spec `LeanNginxSpec.R6_regex_exact`. -/
theorem R6_regex_exact : LeanNginxSpec.R6_regex_exact := by
  unfold LeanNginxSpec.R6_regex_exact
  exact
    ⟨Spec.regexMatches_iff, fun ci p r h s => Spec.regex_alternation ci p r h s,
      fun ci pat r h => Spec.regex_anchors ci pat r h,
      fun p hp r h s => Spec.regex_literal p hp r h s,
      fun p r h s => Spec.regex_ci_lower p r h s, Spec.regex_escape_classes,
      Spec.regex_posix_classes, fun ci p r h => Spec.regex_size_cap ci p r h⟩

end LeanNginxProofs
