import LeanNginx.Bytes
import LeanNginx.Config
import LeanNginx.Proxy
import LeanNginx.ProxyManners
import LeanNginx.Response
import LeanNginx.Shell
import LeanNginx.ShellModel
import LeanNginx.Vocab.SpecShell
/-!
# Vocabulary of `LeanNginx.SpecShellProxy`

Definitions the requirements and specs are stated in, moved unchanged from
`SRC/LEAN/PROOFS/LeanNginx/SpecShellProxy.lean` (which imports this module and proves
their properties). Definitions only: SPECS imports CODE and nothing from PROOFS.
-/

namespace LeanNginx.Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
open LeanNginx LeanNginx.Shell LeanNginx.Model
variable (S : Snap)

/-- Events of the proxy between its request and its close: reads on upstream `i`, writes to
the client. -/
def UpEvs (i : Nat) (ch : Chan) (es : List Ev) : Prop :=
  ∀ e ∈ es, (∃ rx, e = .recv (.up i) rx) ∨ ∃ b, e = .send ch b

/-- The request bytes written upstream. -/
def reqBytes (method target : Bytes) (fields : List (Bytes × Bytes)) (body : ByteArray) : ByteArray :=
  bytesOf (proxyHead method target fields) ++ body

/-- What the client gets of one upstream piece `d` in relay state `st`: the bytes `RelaySt.feed`
says to send, or, when the body is re-chunked for the client (`chunked`, `chunkOut`), those bytes
as one chunk followed by the last chunk if the body ends with this piece (`RelaySt.feedChunked`). -/
def relayPieceWire (chunked : Bool) (st : RelaySt) (d : ByteArray) : Bytes :=
  if chunked then (st.feedChunked d).2 else (st.feed d).2.bytes d

/-- The relay over the pieces read, while it is `waiting`: the final state and the bytes the client
gets. Not re-chunked, this is `RelaySt.run` (`relayRunW_plain`). -/
def relayRunW (chunked : Bool) : RelaySt → List ByteArray → RelaySt × Bytes
  | st, [] => (st, [])
  | st, d :: ds =>
    if st.waiting then
      ((relayRunW chunked (st.feed d).1 ds).1, relayPieceWire chunked st d ++ (relayRunW chunked (st.feed d).1 ds).2)
    else (st, [])

/-- The relay over the pieces read and then, if `eof`, the upstream's close: the state becomes
`RelaySt.close` of the state the pieces left (a close-delimited body is then complete, a counted
or chunked one that has not ended is broken), and a re-chunked body gets the last chunk exactly
when that close completed it (`RelaySt.eofChunked`). -/
def relayRunE (chunked : Bool) (st : RelaySt) (ps : List ByteArray) (eof : Bool) : RelaySt × Bytes :=
  if eof then
    ((relayRunW chunked st ps).1.close,
      (relayRunW chunked st ps).2 ++ (if chunked then (relayRunW chunked st ps).1.eofChunked.2 else []))
  else relayRunW chunked st ps

/-- Did `es` read the close of `ch`? -/
def eofIn (ch : Chan) : List Ev → Bool
  | [] => false
  | .recv c .eof :: es => decide (c = ch) || eofIn ch es
  | _ :: es => eofIn ch es

/-- What `proxyOn` does after connecting to upstream `i`: it writes the request once, first;
the upstream connection is closed last; in between only upstream reads and client writes. The
client gets the upstream's interim heads, then either nginx's 502/504 page (the upstream failed
before a final head), or one head built by `clientFields` from a final `upstreamVerdict` of the
bytes read (`relayFields`: `Transfer-Encoding: chunked` when the body is re-chunked for the
client, `chunkOut`), followed by exactly what `relayRunE` gives for the bytes after that head, the
pieces read and the upstream's close if it was read (unless writing the head failed). The client
connection is kept only if that relay ended complete and the head said where the body ends
(`Content-Length`, no body, or chunked). -/
def ProxyOnTrace (ch : Chan) (i : Nat) (reqB : ByteArray) (head : Bool)
    (adds : List (Bytes × Bytes)) (minor : Nat) (canKeep : Bool) (r : Except IO.Error Out)
    (es : List Ev) : Prop :=
  ∃ E, es = .send (.up i) reqB :: E ∧ Answered ch minor canKeep (KeepOK r) E ∧
    (∃ R, upOnly E = R ++ [.close (.up i)] ∧ Reads (.up i) R) ∧
    ((∃ A b, E = A ++ [.close (.up i), .send ch b] ∧ UpEvs i ch A ∧
        ∃ code fs bd, b.data.toList = renderHead code fs ++ bd ∧ (code = 502 ∨ code = 504)) ∨
     ∃ A B hd pre sep rest code hs fr base keep,
        upstreamVerdict hd = .final code hs fr ∧
        rxData (.up i) A = pre ++ hd ++ sep ++ rest.data.toList ∧
        E = A ++ .send ch (bytesOf (renderHead code
          (relayFields base code hs fr adds keep (chunkOut minor head fr)))) :: B ∧
        ((B = [.close (.up i)] ∧ ∀ o, r ≠ .ok o) ∨
         ∃ B', B = B' ++ [.close (.up i)] ∧ UpEvs i ch B' ∧
           txData ch B' = (relayRunE (chunkOut minor head fr) (RelaySt.start (relayMode head fr))
             (rest :: rxPieces (.up i) B') (eofIn (.up i) B')).2 ∧
           ∀ o, r = .ok o → o.keep = true →
             (relayRunE (chunkOut minor head fr) (RelaySt.start (relayMode head fr))
               (rest :: rxPieces (.up i) B') (eofIn (.up i) B')).1.complete = true ∧
             (fr.delimited || chunkOut minor head fr) = true))

/-- What a proxied request does, for the plan `proxyPlan` chose: the client gets an `Answered`
response; upstream there is nothing (508, 400, `OPTIONS`), or for a forwarded request one
connection attempt: either it failed (and the client got 502), or the request `reqB fields` was
written once, first, and the connection closed last, with only reads in between. -/
def ProxyTrace (ch : Chan) (minor : Nat) (canKeep : Bool) (plan : ProxyPlan) (up : Upstream)
    (reqB : List (Bytes × Bytes) → ByteArray) (r : Except IO.Error Out) (es : List Ev) : Prop :=
  Answered ch minor canKeep (KeepOK r) es ∧ UpShape es ∧
  (∀ fields, plan = .forward fields →
    upOnly es = [.connectFail up] ∨ ∃ i R,
      upOnly es = .connect up i :: .send (.up i) (reqB fields) :: (R ++ [.close (.up i)]) ∧
      Reads (.up i) R) ∧
  ((∀ f, plan ≠ .forward f) → upOnly es = [])

end LeanNginx.Spec
