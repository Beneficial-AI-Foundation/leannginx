import LeanNginxSpec.SECONDARY_SPECS.Locations
/-!
# Correctness: Choosing the location

Primary specs: each is a plain-English statement followed by the `def … : Prop` that it
summarises. Each is the conjunction of secondary specs (`SECONDARY_SPECS/`), which state
the requirements of `SRC/LEAN/PROOFS/LeanNginx/Requirements.lean` in full, with the details.
The proofs are in `SRC/LEAN/PROOFS/LeanNginxProofs/Correctness/Locations.lean`, under the same names.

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
The location that handles a request is chosen by nginx's documented rules: an exact '=' match
first; otherwise the longest matching prefix, used at once if it is '^~'; otherwise the first
matching regex location in the order written; otherwise that longest prefix. Paths are compared
byte for byte, also on case-insensitive file systems, where nginx ignores case in prefix
matching. When no location matches, the server's own settings apply.
-/
def the_location_is_chosen_as_nginx_documents : Prop :=
  R4_location_order ∧
  R5_exact_location_wins

end LeanNginxSpec
