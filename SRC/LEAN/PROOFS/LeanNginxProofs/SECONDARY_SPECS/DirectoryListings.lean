import LeanNginxSpec.SECONDARY_SPECS.DirectoryListings
import LeanNginx.Requirements
/-!
# Proofs of the secondary specs: DirectoryListings

Each secondary spec is a requirement of `LeanNginx/Requirements.lean`, stated again in SPECS;
its proof is the requirement theorem (Lean checks that the statements agree).
-/

namespace LeanNginxProofs

theorem R11_listing_only_if_enabled : LeanNginxSpec.R11_listing_only_if_enabled :=
  LeanNginx.Requirements.R11_listing_only_if_enabled

theorem R23_listing_inert : LeanNginxSpec.R23_listing_inert :=
  LeanNginx.Requirements.R23_listing_inert

end LeanNginxProofs
