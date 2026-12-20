import Challenge.Definitions.LeanNginxSpec.SPECS_FOR_HUMANS.Privacy_and_Security.DirectoryListings

namespace LeanNginxProofs

/-- A folder listing is shown only where 'autoindex on' is in effect. File names cannot put markup or links into the listing page: names are HTML-escaped and every link is a relative link inside the listed folder, so a file called 'javascript:alert(1)' stays a plain file name. -/
theorem folder_listings_only_when_enabled_and_inert : LeanNginxSpec.folder_listings_only_when_enabled_and_inert := sorry

end LeanNginxProofs
