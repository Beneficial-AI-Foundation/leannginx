import LeanNginxSpec.SECONDARY_SPECS.Connections
import LeanNginxSpec.SECONDARY_SPECS.ReverseProxy
import LeanNginxSpec.SECONDARY_SPECS.ServingFiles
/-!
# Stability: Connections

Primary specs: each is a plain-English statement followed by the `def … : Prop` that it
summarises. Each is the conjunction of secondary specs (`SECONDARY_SPECS/`), which state
the requirements of `SRC/LEAN/PROOFS/LeanNginx/Requirements.lean` in full, with the details.
The proofs are in `SRC/LEAN/PROOFS/LeanNginxProofs/Stability/Connections.lean`, under the same names.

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
The server's connection code, run over a model in which the network, the disk and the clock may
do anything (data in any pieces, timeouts, failures, files that change), answers the requests of
a connection one at a time and in order, exactly as the proved functions decide, and closes the
connection exactly once, at the end: a file answer sends the decided file's bytes, a listing
lists the decided folder and a proxied request goes to the decided upstream and target. A
'100 Continue' is sent before the server waits for the request body. That the operating system's
network, file and clock calls behave like the model is assumed.
-/
def connections_follow_the_proved_decisions : Prop :=
  R43_whole_connection ∧
  R63_continue_first ∧
  R77_dispatch ∧
  R44_file_bytes ∧
  R45_proxy_exchange

/--PRIMARY SPEC
An answer relayed from another server is passed on as the proved relay decides: a body cut short
is never presented as complete, and the client connection stays open only if the answer said
where its body ends and it ended there, so leftover bytes are never read as the next answer.
Each forwarded request is sent once and never retried. This is proved over a model of the
network; that the real network calls behave like it is assumed.
-/
def a_relayed_answer_cannot_confuse_the_client_connection : Prop :=
  R42c_proxy_relay ∧
  R45_proxy_exchange ∧
  R48_proxy_http11

/--PRIMARY SPEC
A request whose first line is unusable (such as the old 'GET /path' form without a version, a
malformed method or an unknown version) is refused as soon as that line has arrived, with the
answer the whole request would get, instead of after the header timeout. In a location that
serves files, a method other than GET or HEAD is answered 405 if it is one of the standard HTTP
methods and 501 otherwise.
-/
def unusable_request_lines_are_refused_at_once : Prop :=
  R41_request_line_and_method

end LeanNginxSpec
