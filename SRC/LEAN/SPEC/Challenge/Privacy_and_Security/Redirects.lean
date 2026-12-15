import Challenge.Definitions.LeanNginxSpec.SPECS_FOR_HUMANS.Privacy_and_Security.Redirects

namespace LeanNginxProofs

/-- Every redirect the server makes comes from its configuration or adds the missing slash to a folder's address. A redirect leaves this site only when the configuration writes a full address, and then goes to the host written there (or to the request's own Host where the configuration uses $host); a redirect to a path starts with exactly one '/', or is a relative path (no scheme, no leading '/' or '\'), so a browser can never read it as another site. This covers redirects the server makes itself, not those passed on from another server or written with add_header. -/
theorem redirects_stay_on_this_site_unless_configured : LeanNginxSpec.redirects_stay_on_this_site_unless_configured := sorry

end LeanNginxProofs
