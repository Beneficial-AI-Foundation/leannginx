import LeanNginxSpec.SECONDARY_SPECS.VirtualHosts
/-!
# Correctness: Choosing the server

Primary specs: each is a plain-English statement followed by the `def … : Prop` that it
summarises. Each is the conjunction of secondary specs (`SECONDARY_SPECS/`), which state
the requirements of `SRC/LEAN/PROOFS/LeanNginx/Requirements.lean` in full, with the details.
The proofs are in `SRC/LEAN/PROOFS/LeanNginxProofs/Correctness/VirtualHosts.lean`, under the same names.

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
The server block that answers is chosen by nginx's rules (the first exact name, then the longest
matching wildcard name, then the default server), only among the servers listening on the
address and port the connection came in on. On HTTPS, if the server whose certificate was sent
is not the one the request names, the answer is '421 Misdirected Request'.
-/
def the_server_block_is_chosen_as_nginx_does : Prop :=
  R24_server_choice ∧
  R38_misdirected_and_small

end LeanNginxSpec
