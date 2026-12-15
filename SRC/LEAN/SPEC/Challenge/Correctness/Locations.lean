import Challenge.Definitions.LeanNginxSpec.SPECS_FOR_HUMANS.Correctness.Locations

namespace LeanNginxProofs

/-- The location that handles a request is chosen by nginx's documented rules: an exact '=' match first; otherwise the longest matching prefix, used at once if it is '^~'; otherwise the first matching regex location in the order written; otherwise that longest prefix. Paths are compared byte for byte, also on case-insensitive file systems, where nginx ignores case in prefix matching. When no location matches, the server's own settings apply. -/
theorem the_location_is_chosen_as_nginx_documents : LeanNginxSpec.the_location_is_chosen_as_nginx_documents := sorry

end LeanNginxProofs
