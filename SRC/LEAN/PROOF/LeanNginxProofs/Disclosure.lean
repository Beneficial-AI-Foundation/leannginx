import SPEC.LeanNginxSpec.SPECS_FOR_HUMANS.Privacy.Disclosure
import PROOF.LeanNginx.SpecConfig
import PROOF.LeanNginx.SpecCore
import PROOF.LeanNginx.SpecServe
import PROOF.LeanNginx.SpecAuthRegex

/-!
# Proofs: Privacy, Disclosure

One theorem per spec of `SPECS_FOR_HUMANS/Privacy/Disclosure.lean`, with the spec's name and typed by
it. Each proof cites theorems of the specification suites (`PROOF/LeanNginx/Spec*.lean`).
-/

namespace LeanNginxProofs
open LeanNginx LeanNginx.Proofs

/-- Proof of the spec `LeanNginxSpec.R8_outside_irrelevant`. -/
theorem R8_outside_irrelevant : LeanNginxSpec.R8_outside_irrelevant := by
  unfold LeanNginxSpec.R8_outside_irrelevant
  intro h sv req v raw np hn o₁ o₂
  exact
    Spec.route_outside_irrelevant h sv req v raw np hn o₁ o₂

/-- Proof of the spec `LeanNginxSpec.R11_listing_only_if_enabled`. -/
theorem R11_listing_only_if_enabled : LeanNginxSpec.R11_listing_only_if_enabled := by
  unfold LeanNginxSpec.R11_listing_only_if_enabled
  intro h sv req v np o p hr
  exact
    Spec.route_lists_only_if_enabled h sv req v np o p hr

end LeanNginxProofs
