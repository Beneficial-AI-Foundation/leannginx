import LeanNginx.Bytes
import LeanNginx.Config
import LeanNginx.Response
import LeanNginx.Serve
import LeanNginx.Shell
import LeanNginx.ShellModel
/-!
# Vocabulary of `LeanNginx.SpecShell`

Definitions the requirements and specs are stated in, moved unchanged from
`SRC/LEAN/PROOFS/LeanNginx/SpecShell.lean` (which imports this module and proves
their properties). Definitions only: SPECS imports CODE and nothing from PROOFS.
-/

namespace LeanNginx.Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
open LeanNginx LeanNginx.Shell LeanNginx.Model
variable (S : Snap)

/-- The data bytes read on `ch` in `es`, in order. -/
def rxData (ch : Chan) : List Ev → Bytes
  | [] => []
  | .recv c (.data d) :: es => (if c = ch then d.data.toList else []) ++ rxData ch es
  | _ :: es => rxData ch es

/-- The bytes written on `ch` in `es`, in order. -/
def txData (ch : Chan) : List Ev → Bytes
  | [] => []
  | .send c b :: es => (if c = ch then b.data.toList else []) ++ txData ch es
  | _ :: es => txData ch es

/-- The data pieces read on `ch` in `es`, as the reads returned them. -/
def rxPieces (ch : Chan) : List Ev → List ByteArray
  | [] => []
  | .recv c (.data d) :: es => (if c = ch then [d] else []) ++ rxPieces ch es
  | _ :: es => rxPieces ch es

/-- `es` are reads on `ch` only. -/
def Reads (ch : Chan) (es : List Ev) : Prop := ∀ e ∈ es, ∃ r, e = .recv ch r

/-- `es` are data reads on `ch` only. -/
def DataReads (ch : Chan) (es : List Ev) : Prop := ∀ e ∈ es, ∃ d, e = .recv ch (.data d)

/-- `es` are reads on `ch` that all returned data, except perhaps the last, which then did not
(a timeout, the peer closing, or an error). -/
def ReadsEnd (ch : Chan) (es : List Ev) : Prop :=
  ∃ D L, es = D ++ L ∧ DataReads ch D ∧ (L = [] ∨ ∃ x, L = [.recv ch x] ∧ ∀ d, x ≠ .data d)

/-- `100 Continue` as written. -/
def continueEv (ch : Chan) : Ev := .send ch (bytesOf continueWire)

/-- A final response head as the server writes it: it carries `Date` (the IMF-fixdate of a
second of the server's clock) and the server's `Connection` field, which says `keep-alive` only
when keep-alive is on and the request allows it (`canKeep`). -/
structure HeadOk (canKeep : Bool) (fs : List (Bytes × Bytes)) (hk : Bool) : Prop where
  date : ∃ t, (b!"Date", httpDate t) ∈ fs
  server : ∃ v, (b!"Server", v) ∈ fs
  conn : connHeader hk ∈ fs
  keep : hk = true → canKeep = true

/-- Interim responses as written to a client speaking HTTP/1.`minor`: none, or 1xx heads, and only
when the client is not HTTP/1.0. -/
def Interims (minor : Nat) (b : Bytes) : Prop :=
  b = [] ∨ (minor ≠ 0 ∧ ∃ l : List (Nat × List (Bytes × Bytes)),
    b = l.flatMap (fun x => renderHead x.1 x.2) ∧ ∀ x ∈ l, 100 ≤ x.1 ∧ x.1 < 200)

/-- No read and no close on `ch`. -/
def NoIn (ch : Chan) (es : List Ev) : Prop := ∀ e ∈ es, (∀ r, e ≠ .recv ch r) ∧ e ≠ .close ch

/-- Only writes on `ch`. -/
def Sends (ch : Chan) (es : List Ev) : Prop := ∀ e ∈ es, ∃ b, e = .send ch b

/-- The connection may stay open after the answer `r` only if its head said `keep-alive`. -/
def KeepOK (r : Except IO.Error Out) (hk : Bool) : Prop := ∀ o, r = .ok o → o.keep = true → hk = true

/-- What answering one request wrote on `ch`, as the client reads it: interim responses (1xx,
never to HTTP/1.0), then either nothing more (`return 444`, or a failure before the head), or a
final head that carries `Date`, `Server` and the server's `Connection` field, then content. The
connection stays open (`keepOK`) only after a head that said `keep-alive`, which it says only when
keep-alive is on and the request allows it (`canKeep`). Nothing is read or closed meanwhile. -/
def Answered (ch : Chan) (minor : Nat) (canKeep : Bool) (keepOK : Bool → Prop) (es : List Ev) :
    Prop :=
  NoIn ch es ∧ ∃ ints, Interims minor ints ∧
    ((txData ch es = ints ∧ keepOK false) ∨
     ∃ code fs body hk, txData ch es = ints ++ renderHead code fs ++ body ∧ HeadOk canKeep fs hk ∧
       keepOK hk)

/-- Upstream events: connections and everything on an upstream channel. -/
def Ev.isUp : Ev → Bool
  | .recv (.up _) _ => true
  | .send (.up _) _ => true
  | .close (.up _) => true
  | .connect _ _ => true
  | .connectFail _ => true
  | _ => false

def upOnly (es : List Ev) : List Ev := es.filter Ev.isUp

/-- What one answer did upstream: nothing, one failed connection attempt, or one connection on
which exactly one request was written, then only reads, then the close. -/
def UpShape (es : List Ev) : Prop :=
  upOnly es = [] ∨ (∃ up, upOnly es = [.connectFail up]) ∨
  ∃ up i b R, upOnly es = .connect up i :: .send (.up i) b :: (R ++ [.close (.up i)]) ∧ Reads (.up i) R

end LeanNginx.Spec
