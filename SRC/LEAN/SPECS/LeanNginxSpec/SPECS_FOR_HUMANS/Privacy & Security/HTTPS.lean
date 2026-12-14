import LeanNginxSpec.SECONDARY_SPECS.HTTPS
/-!
# Privacy & Security: HTTPS connections

Primary specs: each is a plain-English statement followed by the `def … : Prop` that it
summarises. Each is the conjunction of secondary specs (`SECONDARY_SPECS/`), which state
the requirements of `SRC/LEAN/PROOFS/LeanNginx/Requirements.lean` in full, with the details.
The proofs are in `SRC/LEAN/PROOFS/LeanNginxProofs/PrivacyAndSecurity/HTTPS.lean`, under the same names.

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
On an HTTPS port, everything the server sends goes inside TLS records: the HTTP bytes as
encrypted application data, complete and in order, with no other records but TLS's own key
updates, and the connection ends with a TLS close_notify alert while it stays within TLS's usage
limits. This is proved over LeanTLS's own model of a connection; that LeanTLS's network code
behaves as that model, and the encryption itself, rest on LeanTLS.
-/
def https_carries_only_encrypted_http_and_ends_cleanly : Prop :=
  R64_tls_records ∧
  R73_tls_wire

end LeanNginxSpec
