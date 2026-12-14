import LeanNginx.Bytes
import LeanNginx.Chunked
import LeanNginx.Http
import LeanNginx.Proxy
import LeanNginx.Route
import LeanNginx.Serve
import LeanNginx.Vocab.Proofs.Route
/-!
# Vocabulary of `LeanNginx.Proofs.Loop`

Definitions the requirements and specs are stated in, moved unchanged from
`SRC/LEAN/PROOFS/LeanNginx/Proofs/Loop.lean` (which imports this module and proves
their properties). Definitions only: SPECS imports CODE and nothing from PROOFS.
-/

namespace LeanNginx
set_option linter.unusedSimpArgs false

/-- What a final answer touches on disk: the file or directory of its source action. -/
def Final.Touches (P : Bytes → Prop) (f : Final) : Prop :=
  match f.source with
  | some a => a.Touches P
  | none => True

/-- Every path a serve program asks about, serves or lists satisfies `P`, whatever the answers. -/
def SStep.Confined (P : Bytes → Prop) : SStep → Prop
  | .done f => f.Touches P
  | .stat p k => P p ∧ ∀ r, (k r).Confined P

/-- The bytes of one request as the connection loop takes it from the stream: empty-line bytes
(CR/LF, ignored before a request), the head (which parses to `r`), the empty line that ends it
(LF LF or LF CR LF), and its body: exactly `Content-Length` bytes, which are the body handed to the
answer; or, for a chunked request, a well-formed chunked encoding, whose data is the body. -/
def RequestWire (r : Request) (body w : Bytes) : Prop :=
  ∃ pre head sep, (∀ c ∈ pre, c = 10 ∨ c = 13) ∧ (sep = [10, 10] ∨ sep = [10, 13, 10]) ∧
    parseRequest head = .ok r ∧
    ((r.chunked = false ∧ body.length = r.contentLength ∧ w = pre ++ head ++ sep ++ body) ∨
     (r.chunked = true ∧ ∃ cs zs x tr, chunkedOk cs zs x tr = true ∧ body = cs.flatMap Chunk.data ∧
        w = pre ++ head ++ sep ++ chunkedWire cs zs x tr))

/-- `l` is the wires of the requests `rs`, in order, back to back, followed by `left`. -/
def PipelineWire : List (Request × Bytes) → Bytes → Bytes → Prop
  | [], l, left => l = left
  | rb :: rs, l, left => ∃ w rest, l = w ++ rest ∧ RequestWire rb.1 rb.2 w ∧ PipelineWire rs rest left

/-- One request taken from a buffer that holds everything the client sent so far, as the
connection loop takes it (`connStep` from position 0; a chunked body read by `chunkNext` from the
bytes after the head): the request, its body, and where the next request starts. -/
def connTake (mb : Nat) (buf : ByteArray) : Option (Request × Bytes × ByteArray) :=
  match connStep buf 0 mb with
  | .serve req _ body rest => some (req, body.data.toList, rest)
  | .chunked req _ piece =>
    match chunkNext mb .start 0 piece with
    | (.done rest, out) => some (req, out, rest)
    | _ => none
  | _ => none

/-- Up to `n` pipelined requests, in the order the connection loop answers them (each answer
keeping the connection open), and the bytes left after them. -/
def pipeline (mb : Nat) : Nat → ByteArray → List (Request × Bytes) × ByteArray
  | 0, buf => ([], buf)
  | n + 1, buf =>
    match connTake mb buf with
    | some (r, b, rest) => ((r, b) :: (pipeline mb n rest).1, (pipeline mb n rest).2)
    | none => ([], buf)

/-- `Main.readChunked` over the pieces it reads (the first: the bytes after the head): the
decoded body and the rest of the last piece, where the next request starts; `none` when it is
refused or the pieces run out first. -/
def chunkLoop (limit : Nat) : ChunkSt → Nat → List ByteArray → Option (Bytes × ByteArray)
  | _, _, [] => none
  | st, total, p :: ps =>
    match chunkNext limit st total p with
    | (.done rest, out) => some (out, rest)
    | (.more st' t', out) => (chunkLoop limit st' t' ps).map fun r => (out ++ r.1, r.2)
    | (.refuse _, _) => none

/-- `Main.relayLoop` over the pieces read from the upstream: the final state and every byte sent
to the client. -/
def RelaySt.run : RelaySt → List ByteArray → RelaySt × Bytes
  | st, [] => (st, [])
  | st, d :: ds =>
    if st.waiting then
      ((st.feed d).1.run ds |>.1, (st.feed d).2.bytes d ++ ((st.feed d).1.run ds).2)
    else (st, [])

end LeanNginx
