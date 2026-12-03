import SPEC.LeanNginxSpec.SPECS_FOR_HUMANS.Security.ListingPages
import PROOF.LeanNginx.SpecConfig
import PROOF.LeanNginx.SpecCore
import PROOF.LeanNginx.SpecServe
import PROOF.LeanNginx.SpecAuthRegex

/-!
# Proofs: Security, Listing pages

One theorem per spec of `SPECS_FOR_HUMANS/Security/ListingPages.lean`, with the spec's name and typed by
it. Each proof cites theorems of the specification suites (`PROOF/LeanNginx/Spec*.lean`).
-/

namespace LeanNginxProofs
open LeanNginx LeanNginx.Proofs

/-- Proof of the spec `LeanNginxSpec.R23_listing_inert`. -/
theorem R23_listing_inert : LeanNginxSpec.R23_listing_inert := by
  unfold LeanNginxSpec.R23_listing_inert
  exact
    ⟨Spec.htmlEscape_no_markup, Spec.autoindexHref_relative, Spec.autoindexHref_attr_safe,
      Spec.autoindexPage_shape⟩

end LeanNginxProofs
