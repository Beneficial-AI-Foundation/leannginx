import LeanNginxSpec.Vocabulary
/-!
# Secondary specs: HTTPS

The requirements these primary specs are made of, each stated in full as a `def … : Prop`
with its requirement text (sentence, details, source). The statements are those of
`SRC/LEAN/PROOFS/LeanNginx/Requirements.lean`; the proof of each spec, under the same name in
`SRC/LEAN/PROOFS/LeanNginxProofs/SECONDARY_SPECS/HTTPS.lean`, is that theorem, so Lean checks
on every build that the two statements are the same.
-/

set_option linter.unusedVariables false

namespace LeanNginxSpec
open LeanNginx LeanNginx.Proofs
open LeanNginx.Spec (securityNames)
open LeanNginx.Spec (rfcFileAnswer rfcStep3 rfcStep4 rfcStep5)
open LeanNginx.Spec (nginxSelect)
open LeanNginx.Model (Sat World Snap mops clientLink mAccept mLink run Chan Ev Rx)
open LeanNginx.Spec (ConnTrace PlainOnTls Clean txData ProxyTrace ProxyOnTrace reqBytes)
open LeanNginx.Spec (Exchange continueEv rxData tlsPlan closeNotify)
open LeanNginx.Spec (argOf LocHeadText hackmeConf serverView ImfFixdate)
open LeanNginx.Spec (Unsupported)
open LeanNginx.Spec (FieldLineRfc TokenRfc FieldValueRfc TCharRfc FieldVCharRfc)
open LeanNginx.Spec (LimLog FreeLog pauseLog limTransRun)
open LeanNginx.Spec (WRec wireOf appData IsKU linkProg)

/--SECONDARY SPEC
**R64. On an `ssl` port, HTTP goes to the TLS link as application data, and the connection
ends with `close_notify`.** For every connection on an `ssl` port (a `ConnTrace` on the TLS channel,
R43), the records it asks its TLS link for are application data records (content type 23, never
empty) that carry, in order, exactly the HTTP bytes the connection sends, followed by exactly one
`close_notify` alert, the last record; nothing goes to the plain socket (R43). The record
`LeanTLS.Server.Conn.close` sends opens to that alert (LeanTLS's record round-trip). What LeanTLS
puts on the wire for these requests is R73.
Source: RFC 9112 §9.7, §9.8; RFC 9846 §5.1, §6.1.
-/
def R64_tls_records : Prop :=
    (∀ (cx : Shell.Ctx) (sc : Bytes) (sni : Option Bytes) (p : Bytes) (es : List Ev),
      ConnTrace cx .tls sc sni p es →
      ∃ pre, tlsPlan es = pre ++ [(21, closeNotify)] ∧ (∀ r ∈ pre, r.1 = 23 ∧ r.2 ≠ []) ∧
        pre.flatMap (·.2) = txData .tls es) ∧
    (∀ (key iv : ByteArray) (seq : Nat),
      let r := LeanTLS.Record.sealRecord key iv seq 21 ⟨closeNotify.toArray⟩
      LeanTLS.Record.openRecord key iv seq (r.extract 0 5) (r.extract 5 r.size) =
        some (⟨closeNotify.toArray⟩, 21))

/--SECONDARY SPEC
**R73. On an `ssl` port, the wire carries exactly the HTTP bytes as TLS application data, and
ends with `close_notify`.** For every connection on an `ssl` port (a `ConnTrace` on the TLS channel,
R43), every LeanTLS connection after its handshake (not failed, sending under traffic secret `sec`
from sequence number `n`) and every wait of its reads: if what the TLS link does for the
connection's events (`linkProg`: LeanTLS's `Conn.write` for each send, `Conn.read` for each read,
`Conn.close` for the close, as `tlsLinkOf` runs them) succeeds over LeanTLS's model, then
everything it sent is protected records, each of which opens to its content and type under its
keys, such that: the application data records (type 23) carry, in order and concatenated, exactly
the bytes the connection's HTTP layer sent (`txData .tls es`), before and after any KeyUpdate; every
other record before the last is a KeyUpdate that LeanTLS sent itself (before a key reaches its
usage limit, RFC 9846 §5.5, or answering the peer, §4.7.3); and the last record is close_notify,
whenever every write was below 2^37 bytes, the key had a record to spare after the handshake and
the epoch limit of KeyUpdates was not reached (otherwise nothing follows the records above). The
link's send, close and read are exactly LeanTLS's `writeOp`, `closeOp` (the socket is shut down
only after it) and `Conn.read`, run by LeanTLS's interpreter on the connection's effects.
Trusted: LeanTLS's socket effects behave as its model (see "Outside this contract", 1).
Source: RFC 9112 §9.7, §9.8; RFC 9846 §5.1, §5.5, §4.7.3, §6.1.
-/
def R73_tls_wire : Prop :=
    (∀ (cx : Shell.Ctx) (sc : Bytes) (sni : Option Bytes) (p : Bytes) (es : List Ev),
      ConnTrace cx .tls sc sni p es →
      ∀ (wait : Nat → Nat) (kl : Nat) (sec : ByteArray) (n : Nat) (w w' : LeanTLS.Model.World),
      w.st.failed = false → w.st.wr = some (LeanTLS.Model.dirAt sec kl n) →
      LeanTLS.Model.run (linkProg wait 0 es) w = (.ok (), w') →
      ∃ (body tail : List WRec),
        LeanTLS.Model.flat w'.out = LeanTLS.Model.flat w.out ++ wireOf kl (body ++ tail) ∧
        (∀ r ∈ body ++ tail, LeanTLS.Record.openRecord (LeanTLS.TLS13.trafficKeys r.sec kl).key
          (LeanTLS.TLS13.trafficKeys r.sec kl).iv r.seq ((r.bytes kl).extract 0 5)
          ((r.bytes kl).extract 5 (r.bytes kl).size) = some (r.c, r.ty)) ∧
        appData body = txData .tls es ∧ (∀ r ∈ body, r.ty = 23 ∨ IsKU r) ∧
        (tail = [] ∨ ∃ s q, tail = [⟨s, q, 21, LeanTLS.alertBody 0⟩]) ∧
        ((∀ b, Ev.send .tls b ∈ es → b.size < 2 ^ 37) → n < LeanTLS.keyRecordLimit →
          w'.st.kuSent < LeanTLS.maxKeyUpdates → tail ≠ [])) ∧
    (∀ (t : LeanTLS.Server.Conn) (sd : Std.Async.Async Unit) (lim : Nat → Std.Async.Async Unit),
      (∀ b, (tlsLinkOf t sd lim).send b = (LeanTLS.writeOp b).interp t.effects) ∧
      (tlsLinkOf t sd lim).close = (do LeanTLS.closeOp.interp t.effects; sd) ∧
      (∀ ms, (tlsLinkOf t sd lim).recv ms = t.read ms))

/--SECONDARY SPEC
**R76. A certificate is only chosen from a server listening on the connection's address and
port.** nginx takes the servers whose `listen` matches the local address and port a connection was
accepted on, and only among them looks at the SNI name or the default server. For every
configuration, local address `la` (what `getsockname` reports for the connection; `unknown` if it
could not be read), port and SNI name, the TLS identity of a handshake (`pickIdentityAt`, which the
shell runs over the whole configuration with each server's certificate by its index) is the
identity of a configured server with a `listen` on that port that names `la` (IPv4-mapped IPv6 read
as IPv4), or names every address while no server names `la` on that port. So the certificate of a
`listen 127.0.0.1:443 ssl` server is never sent on a connection to another address, whatever SNI
name the client sends. Among those servers, the server `certServer` picks (the SNI name's, or the
default without SNI) gives its own certificate when it has one. When every `listen` on the port is
for every address, the choice is `pickIdentityBy`'s over the whole configuration. Trusted (not
proved): that the shell passes the accepted socket's local address and port.
Source: nginx "How nginx processes a request", `listen`, `ssl_certificate`, `server_name`;
CWE-668.
-/
def R76_cert_local_address : Prop :=
    (∀ {α : Type} (ident : Nat → Option α) (servers : List Server) (la : ClientAddr)
      (port : Nat) (sni : Option Bytes) (i : α),
      pickIdentityAt ident servers la port sni = some i →
      ∃ s0 ∈ servers, ident s0.idx = some i ∧ ∃ l ∈ s0.listens, l.port = port ∧
        ((la.unmapped ≠ .unknown ∧ listenAddr l = some la.unmapped) ∨
         (listenAddr l = none ∧ ∀ s' ∈ servers, ∀ l' ∈ s'.listens, l'.port = port →
            la.unmapped = .unknown ∨ listenAddr l' ≠ some la.unmapped))) ∧
    (∀ {α : Type} (ident : Nat → Option α) (servers : List Server) (la : ClientAddr)
      (port : Nat) (sni : Option Bytes) (sv : Server) (i : α),
      certServer (localServers servers la port) port sni = some sv → ident sv.idx = some i →
      pickIdentityAt ident servers la port sni = some i) ∧
    (∀ {α : Type} (ident : Nat → Option α) (servers : List Server) (la : ClientAddr)
      (port : Nat) (sni : Option Bytes),
      (∀ s ∈ servers, ∀ l ∈ s.listens, l.port = port → listenAddr l = none) →
      pickIdentityAt ident servers la port sni =
        pickIdentityBy (fun sv => ident sv.idx) servers port sni)

end LeanNginxSpec
