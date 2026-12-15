import LeanNginxSpec.SECONDARY_SPECS.ReverseProxy
/-!
# Correctness: Passing requests on

Primary specs: each is a plain-English statement followed by the `def … : Prop` that it
summarises. Each is the conjunction of secondary specs (`SECONDARY_SPECS/`), which state
the requirements of `SRC/LEAN/PROOFS/LeanNginx/Requirements.lean` in full, with the details.
The proofs are in `SRC/LEAN/PROOFS/LeanNginxProofs/Correctness/ReverseProxy.lean`, under the same names.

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
The proxy speaks HTTP/1.1 to the other server and passes the client's headers on unchanged and
in order, Authorization and conditional headers included, except connection-specific ones, those
proxy_set_header names, Via (it adds its own entry) and Max-Forwards on OPTIONS (it lowers it);
the other server's headers come back unchanged and in order, except connection-specific ones and
those the proxy writes itself. A proxy_pass that points back at the server itself is refused by
'nginx -t' when it names one of the server's own listen addresses, and a loop through other
names stops at its second pass with '508 Loop Detected', unless another proxy in the loop
removes the Via header.
-/
def the_proxy_passes_headers_on_unchanged_and_does_not_loop : Prop :=
  R35_proxy_manners ∧
  R40d_proxy_fields ∧
  R62_proxy_conditionals_and_classes

end LeanNginxSpec
