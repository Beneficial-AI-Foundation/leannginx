import LeanNginxSpec.SPECS_FOR_HUMANS.«Privacy & Security».DirectoryListings
import LeanNginxProofs.SECONDARY_SPECS.DirectoryListings
/-!
# Proofs: Privacy & Security, Folder listings

Each primary spec is proved from the proofs of the secondary specs it is made of.
-/

namespace LeanNginxProofs

theorem folder_listings_only_when_enabled_and_inert : LeanNginxSpec.folder_listings_only_when_enabled_and_inert := by
  unfold LeanNginxSpec.folder_listings_only_when_enabled_and_inert
  exact ⟨R11_listing_only_if_enabled,
    R23_listing_inert⟩

end LeanNginxProofs
