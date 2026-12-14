import LeanNginxSpec.SECONDARY_SPECS.Configuration
/-!
# Privacy & Security: What nginx -t accepts

Primary specs: each is a plain-English statement followed by the `def … : Prop` that it
summarises. Each is the conjunction of secondary specs (`SECONDARY_SPECS/`), which state
the requirements of `SRC/LEAN/PROOFS/LeanNginx/Requirements.lean` in full, with the details.
The proofs are in `SRC/LEAN/PROOFS/LeanNginxProofs/PrivacyAndSecurity/Configuration.lean`, under the same names.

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
If 'nginx -t' accepts a configuration, every directive in it is implemented and allowed where it
stands, or is on a fixed list of settings that have no effect here, each of which gets a warning
except process and buffer settings. nginx's access-control and rewriting directives that
leannginx does not implement (such as satisfy, if, rewrite and limit_except), named and nested
locations, regex server names and 'error_page … =code' are refused, never silently ignored.
-/
def nginx_t_refuses_what_the_server_would_not_enforce : Prop :=
  R28_closed_world ∧
  R52_refused_forms ∧
  R54_no_silent_knobs ∧
  R59_unsupported_refused

end LeanNginxSpec
