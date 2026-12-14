import LeanNginxSpec.SECONDARY_SPECS.DirectoryListings
/-!
# Privacy & Security: Folder listings

Primary specs: each is a plain-English statement followed by the `def … : Prop` that it
summarises. Each is the conjunction of secondary specs (`SECONDARY_SPECS/`), which state
the requirements of `SRC/LEAN/PROOFS/LeanNginx/Requirements.lean` in full, with the details.
The proofs are in `SRC/LEAN/PROOFS/LeanNginxProofs/PrivacyAndSecurity/DirectoryListings.lean`, under the same names.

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
A folder listing is shown only where 'autoindex on' is in effect. File names cannot put markup
or links into the listing page: names are HTML-escaped and every link is a relative link inside
the listed folder, so a file called 'javascript:alert(1)' stays a plain file name.
-/
def folder_listings_only_when_enabled_and_inert : Prop :=
  R11_listing_only_if_enabled ∧
  R23_listing_inert

end LeanNginxSpec
