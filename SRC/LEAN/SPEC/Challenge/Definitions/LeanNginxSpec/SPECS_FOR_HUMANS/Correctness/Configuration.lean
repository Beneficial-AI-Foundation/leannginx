import LeanNginxSpec.SECONDARY_SPECS.Configuration
/-!
# Correctness: What the configuration means

Primary specs: each is a plain-English statement followed by the `def … : Prop` that it
summarises. Each is the conjunction of secondary specs (`SECONDARY_SPECS/`), which state
the requirements of `SRC/LEAN/PROOFS/LeanNginx/Requirements.lean` in full, with the details.
The proofs are in `SRC/LEAN/PROOFS/LeanNginxProofs/Correctness/Configuration.lean`, under the same names.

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
If 'nginx -t' accepts a configuration, the server runs exactly what its text says: servers and
locations in the order written, each location's alias from its own block and its root, password
file and password setting from the nearest block that sets them, relative root and alias paths
resolved against the -p prefix, the password file against the configuration file's directory, as
nginx does, and quoted text decoded as nginx decodes it. Reading the files and expanding include
is assumed to be done correctly ('nginx -t' refuses an include with a block, or with a pattern
other than '*' in the file name, instead of reading it in part).
-/
def the_configuration_means_what_its_text_says : Prop :=
  R27_config_faithful ∧
  R46_config_paths

end LeanNginxSpec
