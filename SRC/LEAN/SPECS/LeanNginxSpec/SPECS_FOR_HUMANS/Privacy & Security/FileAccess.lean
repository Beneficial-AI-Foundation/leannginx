import LeanNginxSpec.SECONDARY_SPECS.FileAccess
/-!
# Privacy & Security: Which files a request can reach

Primary specs: each is a plain-English statement followed by the `def … : Prop` that it
summarises. Each is the conjunction of secondary specs (`SECONDARY_SPECS/`), which state
the requirements of `SRC/LEAN/PROOFS/LeanNginx/Requirements.lean` in full, with the details.
The proofs are in `SRC/LEAN/PROOFS/LeanNginxProofs/PrivacyAndSecurity/FileAccess.lean`, under the same names.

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
Whatever path a request asks for, every file the server sends and every folder it lists is
inside the folder set for the matching location (its root or alias), also after an index file or
try_files passes the request on internally. The path is decoded only once and cleaned of '.',
'..' and empty parts before it is used. This is about the paths the server builds: a symbolic
link inside the folder can still point elsewhere.
-/
def served_files_stay_inside_the_location_folder : Prop :=
  R3_path_normalisation ∧
  R7_no_traversal ∧
  R13_internal_redirects

/--PRIMARY SPEC
Files outside the matching location's folder cannot change how the server answers a request
there: two disks that agree inside that folder get the same answer, so a request cannot reveal
whether a file exists elsewhere on the machine. This is proved for the server's decision within
one location, before any internal redirect.
-/
def files_outside_the_folder_cannot_change_the_answer : Prop :=
  R8_outside_irrelevant

end LeanNginxSpec
