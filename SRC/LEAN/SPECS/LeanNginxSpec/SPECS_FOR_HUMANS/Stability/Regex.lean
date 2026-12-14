import LeanNginxSpec.SECONDARY_SPECS.Regex
/-!
# Stability: Regular expressions

Primary specs: each is a plain-English statement followed by the `def … : Prop` that it
summarises. Each is the conjunction of secondary specs (`SECONDARY_SPECS/`), which state
the requirements of `SRC/LEAN/PROOFS/LeanNginx/Requirements.lean` in full, with the details.
The proofs are in `SRC/LEAN/PROOFS/LeanNginxProofs/Stability/Regex.lean`, under the same names.

Assumptions (the same for every spec; see "Assumptions" in `README.md` and "Outside this
contract" in `SRC/LEAN/PROOFS/LeanNginx/Requirements.lean`): the proofs are about the server's Lean
code. The operating system's network, file and clock calls are assumed to do what the server's
model of them says, and LeanTLS's socket code what LeanTLS's model says. Trusted as well: the Lean
kernel, the Lean and C compilers, the Lean runtime and libuv, the C in `SRC/NATIVE/reuseport.c`,
LeanTLS (its own proofs and trusted base) and lean-zip (whose C primitives the server runs). Where
a spec rests on more than this, its text says so.
-/

namespace LeanNginxSpec

/--PRIMARY SPEC
Location regexes are matched exactly as compiled, and the translation is proved faithful for
these parts of nginx's pattern syntax: anchors ('^', '$'), top-level alternatives, plain text,
case-insensitive '~*' and character classes. $1 … $9 are the parts PCRE's documented search
would capture. Matching reads the path once without backtracking, so the work per byte is
bounded by a number that depends only on the pattern (it can be large for an unusual pattern)
and cannot be driven up by a crafted request.
-/
def regex_locations_match_without_backtracking : Prop :=
  R6_regex_exact ∧
  R68_regex_captures

end LeanNginxSpec
