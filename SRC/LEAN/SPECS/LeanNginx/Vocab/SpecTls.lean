import LeanNginx.Bytes
import LeanNginx.Config
import LeanNginx.ShellModel
import LeanNginx.TlsLink
import LeanTLS.Bytes
import LeanTLS.Client
import LeanTLS.KeySchedule
import LeanTLS.Record
import LeanTLS.Spec.IOModel
/-!
# Vocabulary of `LeanNginx.SpecTls`

Definitions the requirements and specs are stated in, moved unchanged from
`SRC/LEAN/PROOFS/LeanNginx/SpecTls.lean` (which imports this module and proves
their properties). Definitions only: SPECS imports CODE and nothing from PROOFS.
-/

namespace LeanNginx.Spec
open LeanTLS LeanTLS.TLS13 LeanTLS.Record LeanTLS.Eng LeanTLS.Model

/-- A protected TLS record (RFC 9846 §5.2): the traffic secret whose keys seal it, its sequence
number, its content type and its content (the plaintext). -/
structure WRec where
  sec : ByteArray
  seq : Nat
  ty : UInt8
  c : ByteArray

/-- The record's bytes on the wire: `sealRecord` under the traffic keys of its secret (AEAD key
length `kl`) and its sequence number. -/
def WRec.bytes (kl : Nat) (r : WRec) : ByteArray :=
  sealRecord (trafficKeys r.sec kl).key (trafficKeys r.sec kl).iv r.seq r.ty r.c

/-- The bytes of records `rs`, one after the other. -/
def wireOf (kl : Nat) (rs : List WRec) : ByteArray := flat (rs.map (WRec.bytes kl))

/-- The application data records carry: the contents of the records of type 23, in order. -/
def appData : List WRec → List UInt8
  | [] => []
  | r :: rs => (if r.ty = 23 then r.c.data.toList else []) ++ appData rs

/-- The KeyUpdate message LeanTLS sends on its own (`update_not_requested`, RFC 9846 §4.7.3). -/
def kuMsg : ByteArray := hsMsg 24 (u8 0)

/-- A record carrying that KeyUpdate. -/
def IsKU (r : WRec) : Prop := r.ty = 22 ∧ r.c = kuMsg

/-- What the TLS link (`tlsLinkOf`) does for one event of a connection, as a LeanTLS engine
program: a send on the TLS channel is `Conn.write` (`writeOp`), a read on it is `Conn.read`
(`readOp false ms none`, with the read's wait `ms`), closing it is `Conn.close` (`closeOp`); events
of other channels (upstreams) do not touch this connection. -/
def linkOp (ms : Nat) : Model.Ev → Prog Unit
  | .send .tls b => writeOp b
  | .recv .tls _ => readOp false ms none >>= fun _ => Pure.pure ()
  | .close .tls => closeOp
  | _ => Pure.pure ()

/-- The link's program for a connection's events, in order; the `k`-th read waits `wait k`. -/
def linkProg (wait : Nat → Nat) : Nat → List Model.Ev → Prog Unit
  | _, [] => Pure.pure ()
  | k, e :: es => linkOp (wait k) e >>= fun _ => linkProg wait (k + 1) es

end LeanNginx.Spec
