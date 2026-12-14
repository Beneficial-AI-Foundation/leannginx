import LeanNginx.Bytes
import LeanNginx.Config
import LeanNginx.Http
import LeanNginx.Limit
import LeanNginx.Response
import LeanNginx.Route
import LeanNginx.Serve
import LeanNginx.Shell
import LeanNginx.ShellModel
import LeanNginx.Vocab.Proofs.Loop
import LeanNginx.Vocab.SpecShell
/-!
# Vocabulary of `LeanNginx.SpecShellConn`

Definitions the requirements and specs are stated in, moved unchanged from
`SRC/LEAN/PROOFS/LeanNginx/SpecShellConn.lean` (which imports this module and proves
their properties). Definitions only: SPECS imports CODE and nothing from PROOFS.
-/

namespace LeanNginx.Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
open LeanNginx LeanNginx.Shell LeanNginx.Model
variable (S : Snap)

/-- `f` is what the stat program `p` gives for some answers to its questions. -/
def _root_.LeanNginx.SStep.Yields : SStep → Final → Prop
  | .done f, g => f = g
  | .stat _ k, g => ∃ a, (k a).Yields g

/-- The answer the shell sends for `f` (an internal-redirect cycle is a 500, and so is a `limit`
question left after the shell's question budget). -/
def finalOf (cx : Shell.Ctx) : Final → Final
  | .cycle _ => cycleFinal cx.http
  | .limit .. => errorFinal cx.http 500 []
  | f => f

/-- What answering one request did on `ch`: an `Answered` response (keep-alive only when the
request allows it, and the connection stays open only after a head saying so), the upstream side
in `UpShape`, and the response is the one `answerRequest` decided for some answers to its file
questions, with the `limit_req`/`limit_conn` gates `g` the limiter decided (`withGates`; see
`SpecShellLimit.lean` for the limiter's side): an in-memory answer is exactly `simpleWire` of it,
`return 444` writes nothing. -/
def Handled (cx : Shell.Ctx) (ch : Chan) (sc : Bytes) (sni : Option Bytes) (req : Request)
    (r : Except IO.Error Out) (A : List Ev) : Prop :=
  Answered ch req.minor (cx.http.keepaliveTimeout != 0 && req.keepAlive) (KeepOK r) A ∧ UpShape A ∧
  ∃ g f, (answerRequest cx.http cx.port (sc == b!"https") sni req
      (withGates g (requestVars cx.port (ofStr cx.peer) cx.client sc req)) (usersFor cx.users)).Yields f ∧
    (∀ code ct b ex, finalOf cx f = .simple code ct b ex → ∃ t,
      txData ch A = simpleWire (req.method == b!"HEAD") code
        (baseHeaders cx.http.serverTokens (httpDate t)) ct b
        (ex ++ [connHeader (keepAfter cx.http.keepaliveTimeout req code true)])) ∧
    (finalOf cx f = .close → A = [])

/-- The bytes `b` hold a request head that parses to `q`. -/
def HeadIn (b : Bytes) (q : Request) : Prop := ∃ i j, parseRequest (b.extract i j) = .ok q

/-- The reads `R` from `pend` were all made while the request's head was incomplete: before each
of them, the bytes held (`pend` and the data of the reads before it) did not yet hold a whole head
(`connStep` still said `readHead`). So once a head is complete nothing more is read before the
server acts on it: a `100 Continue` right after `R` is sent without waiting for any content
(RFC 9110 §10.1.1). -/
def HeadReads (mb : Nat) (ch : Chan) (pend : Bytes) (R : List Ev) : Prop :=
  ∀ j, j < R.length → ∀ b : ByteArray, b.data.toList = pend ++ rxData ch (R.take j) →
    ∃ k, connStep b 0 mb = .readHead k

/-- A `100 Continue` sent at the end of a connection answers an HTTP/1.1 head read on it that
asked for one. -/
def ContinueOK (ch : Chan) (b : Bytes) (C : List Ev) : Prop :=
  C = [] ∨ (C = [continueEv ch] ∧ ∃ q, q.wants100Continue = true ∧ HeadIn b q)

/-- One exchange on `ch`: data reads (`R1`), at most one `100 Continue` (only if the request
asks for it), data reads (`R2`), then the answer (`A`). The bytes held before (`pend`) followed by
the data read are exactly the request's wire followed by what is held after (`pend'`); the answer
is `Handled`; and the connection goes on only if the answer kept it (which needs a head saying
`keep-alive`). -/
def Exchange (cx : Shell.Ctx) (ch : Chan) (sc : Bytes) (sni : Option Bytes) (pend pend' : Bytes)
    (keep : Bool) (E : List Ev) : Prop :=
  ∃ R1 C R2 A req body w r, E = R1 ++ C ++ R2 ++ A ∧ DataReads ch R1 ∧
    HeadReads (bodyLimit cx.http) ch pend R1 ∧ DataReads ch R2 ∧
    (C = [] ∨ (req.wants100Continue = true ∧ C = [continueEv ch])) ∧
    pend ++ rxData ch (R1 ++ R2) = w ++ pend' ∧ RequestWire req body w ∧
    Handled cx ch sc sni req r A ∧ (keep = true → ∃ o, r = .ok o ∧ o.keep = true)

/-- **What a connection does on its channel `ch`**, from the bytes `pend` already held: exchanges
(each kept open only after a `keep-alive` head), ending with exactly one close, after which
nothing happens. The ending is one of: reads that stop (at most one 100 Continue among them; the
last read, if it did not return data, is a timeout, the peer closing, or an error, and the close
follows it at once); a refused request (nginx's error page with `Connection: close`); or a last
exchange. -/
inductive ConnTrace (cx : Shell.Ctx) (ch : Chan) (sc : Bytes) (sni : Option Bytes) :
    Bytes → List Ev → Prop
  | close {pend : Bytes} {D C R : List Ev} : DataReads ch D → HeadReads (bodyLimit cx.http) ch pend D →
      ContinueOK ch (pend ++ rxData ch D) C →
      ReadsEnd ch R → ConnTrace cx ch sc sni pend (D ++ C ++ R ++ [.close ch])
  | refuse {pend : Bytes} {D C R A : List Ev} : DataReads ch D → HeadReads (bodyLimit cx.http) ch pend D →
      ContinueOK ch (pend ++ rxData ch D) C →
      DataReads ch R → Sends ch A →
      (∃ code fs bd, txData ch A = renderHead code fs ++ bd ∧ HeadOk true fs false) →
      ConnTrace cx ch sc sni pend (D ++ C ++ R ++ A ++ [.close ch])
  | keep {pend pend' : Bytes} {E rest : List Ev} : Exchange cx ch sc sni pend pend' true E →
      ConnTrace cx ch sc sni pend' rest → ConnTrace cx ch sc sni pend (E ++ rest)
  | last {pend pend' : Bytes} {E : List Ev} : Exchange cx ch sc sni pend pend' false E →
      ConnTrace cx ch sc sni pend (E ++ [.close ch])

/-- nginx's answer to plain HTTP on a TLS port, as written. -/
def PlainOnTls (cx : Shell.Ctx) (b : ByteArray) : Prop :=
  ∃ t, b.data.toList = simpleWire false 400 (baseHeaders cx.http.serverTokens (httpDate t))
    b!"text/html" (plainOnTlsPage cx.http.serverTokens) [connHeader false]

/-- No close of `ch`, and every read of `ch` returned data. -/
def Clean (ch : Chan) (es : List Ev) : Prop :=
  ∀ e ∈ es, e ≠ .close ch ∧ ∀ x, e = .recv ch x → ∃ d, x = .data d

end LeanNginx.Spec
