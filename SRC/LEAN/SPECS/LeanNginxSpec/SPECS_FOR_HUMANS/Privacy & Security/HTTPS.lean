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
On an HTTPS port, once the TLS handshake has succeeded, everything the server sends goes inside
TLS records: the HTTP bytes as encrypted application data, complete and in order, with no other
records but TLS's own key updates, and when LeanTLS's reads and writes on the connection
succeed, the connection ends with a TLS close_notify alert while it stays within TLS's usage
limits (a client that sends a record that does not decrypt gets TLS's bad_record_mac alert
instead). A client that speaks plain HTTP to an HTTPS port gets nginx's plaintext 400 answer. This is proved over LeanTLS's own model of a connection; that LeanTLS's network code
behaves as that model, and the encryption itself, rest on LeanTLS.
-/
def https_carries_only_encrypted_http_and_ends_cleanly : Prop :=
  R64_tls_records ∧
  R73_tls_wire

/--PRIMARY SPEC
A certificate is only ever chosen from a server whose listen matches the address and port the
connection was accepted on: the certificate of a server with 'listen 127.0.0.1:443 ssl' is never
sent on a connection to another address, whatever name the client asks for (SNI). Among those
servers the one the SNI name selects (or the default server) gives its own certificate, and where
every listen on the port is for every address the choice is the same as without this rule. This
assumes the operating system reports the connection's local address correctly.
-/
def certificates_come_only_from_the_connections_address : Prop :=
  R76_cert_local_address

end LeanNginxSpec
