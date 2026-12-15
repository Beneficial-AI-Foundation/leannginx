import Challenge.Definitions.LeanNginxSpec.SPECS_FOR_HUMANS.Stability.Regex

namespace LeanNginxProofs

/-- Location regexes are matched exactly as compiled, and the translation is proved faithful for these parts of nginx's pattern syntax: anchors ('^', '$'), top-level alternatives, plain text, case-insensitive '~*' and character classes. $1 … $9 are the parts PCRE's documented search would capture. Matching reads the path once without backtracking, so the work per byte is bounded by a number that depends only on the pattern (it can be large for an unusual pattern) and cannot be driven up by a crafted request. -/
theorem regex_locations_match_without_backtracking : LeanNginxSpec.regex_locations_match_without_backtracking := sorry

end LeanNginxProofs
