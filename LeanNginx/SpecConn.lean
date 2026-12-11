import LeanNginx.SpecServe
import LeanNginx.SpecChunked
import LeanNginx.SpecReqLine
import LeanNginx.SpecCond
import LeanNginx.SpecRfc
import LeanNginx.SpecAuthRegex
import LeanNginx.Proofs.FrameAgree
/-!
# Specification of the connection loop and of what the shell takes from outside

`Main.lean` used to compute where a request's body ends and where the next request starts, read
the upstream's body, and fill in the request's variables itself. Those decisions are now pure
functions (`connStep`, `chunkNext`, `upHeadStep`, `RelaySt.feed`, `requestVars`, `clientOf`,
`userTable`/`usersFor`, `pickIdentityBy`), and the shell only does I/O around them. This file
states, for all inputs, what they guarantee:

1. **No request smuggling.** The requests the loop answers are, in order, consecutive pieces of the
   byte stream: each one's head, its empty line, and its body as framed (exactly `Content-Length`
   bytes, or a well-formed chunked encoding); the next request starts exactly after it, never at
   the body's start or inside it (`pipeline_sound`, `connStep_serve_wire`,
   `connStep_chunked_wire`). Conflicting framing is refused with 400 and the connection closed.
2. **Resource bounds** in the loop: the head buffer, the body, the timeouts.
3. **The proxy's body relay** keeps the client connection in step whatever the upstream sends.
4. **The values from outside**: the client address is the socket's peer, `$server_name` comes from
   the configuration, the user files are read in order, and the TLS identity belongs to a server
   on the connection's port.

Same rules as `Spec.lean`: every theorem has a docstring, `./audit.sh` checks the axioms.
(nginx-tests: `http_keepalive.t`, `http_pipelining.t`, `body.t`, `proxy_chunked.t`.)
-/

set_option linter.unusedSimpArgs false

namespace LeanNginx.Spec
open LeanNginx LeanNginx.Proofs

/-! ## 0. Bytes of a buffer -/

theorem ba_extract_toList (b : ByteArray) (s e : Nat) :
    (b.extract s e).data.toList = b.data.toList.extract s e := by
  rw [ByteArray.data_extract, Array.toList_extract]

theorem ba_extract_end (b : ByteArray) (s : Nat) :
    (b.extract s b.size).data.toList = b.data.toList.drop s := by
  rw [ba_extract_toList, List.extract_eq_take_drop, size_eq]
  exact List.take_of_length_le (by simp)

theorem ba_size_extract (b : ByteArray) (s e : Nat) (h : e ≤ b.size) :
    (b.extract s e).size = e - s := by
  rw [size_eq, ba_extract_toList, List.extract_eq_take_drop, List.length_take, List.length_drop]
  rw [size_eq] at h
  omega

theorem ba_append_toList (a b : ByteArray) :
    (a ++ b).data.toList = a.data.toList ++ b.data.toList := by
  simp [ByteArray.data_append, Array.toList_append]

/-- A buffer agrees with itself followed by anything. -/
theorem agree_append (buf d : ByteArray) : AgreeBelow buf (buf ++ d) buf.size := fun i hi =>
  ⟨hi, by rw [ByteArray.size_append]; omega, (get!_append buf d i hi).symm⟩

/-! ## 1. What `connStep` does: `frame`'s verdict, cut at its positions -/

theorem connStep_readHead_inv (buf : ByteArray) (k mb k' : Nat)
    (h : connStep buf k mb = .readHead k') : frame buf k mb = .needHead k' ∧ earlyReject buf = none := by
  unfold connStep at h
  split at h
  · rename_i k'' hf
    split at h
    · cases h
    · rename_i hr
      cases h
      exact ⟨hf, hr⟩
  all_goals cases h

theorem connStep_readBody_inv (buf : ByteArray) (k mb : Nat) (req : Request) (need : Nat)
    (h : connStep buf k mb = .readBody req need) :
    ∃ bs, frame buf k mb = .needBody req bs ∧ need = bs + req.contentLength := by
  unfold connStep at h
  split at h
  · split at h <;> cases h
  all_goals try (cases h; done)
  rename_i r bs hf
  cases h
  exact ⟨bs, hf, rfl⟩

theorem connStep_serve_inv (buf : ByteArray) (k mb : Nat) (req : Request) (line : Bytes)
    (body rest : ByteArray) (h : connStep buf k mb = .serve req line body rest) :
    ∃ hs he bs be, frame buf k mb = .ready req hs he bs be ∧ body = buf.extract bs be ∧
      rest = buf.extract be buf.size := by
  unfold connStep at h
  split at h
  · split at h <;> cases h
  all_goals try (cases h; done)
  rename_i r hs he bs be hf
  cases h
  exact ⟨hs, he, bs, be, hf, rfl, rfl⟩

theorem connStep_chunked_inv (buf : ByteArray) (k mb : Nat) (req : Request) (line : Bytes)
    (piece : ByteArray) (h : connStep buf k mb = .chunked req line piece) :
    ∃ hs he bs, frame buf k mb = .chunked req hs he bs ∧ piece = buf.extract bs buf.size := by
  unfold connStep at h
  split at h
  · split at h <;> cases h
  all_goals try (cases h; done)
  rename_i r hs he bs hf
  cases h
  exact ⟨hs, he, bs, hf, rfl⟩

theorem connStep_refuse_inv (buf : ByteArray) (k mb code : Nat) (ho : Bool) (req : Option Request)
    (line : Bytes) (h : connStep buf k mb = .refuse code ho req line) :
    (frame buf k mb = .tooLarge ∧ code = tooLargeCode buf) ∨
    (∃ s e, frame buf k mb = .bad code s e) ∨
    (∃ r, frame buf k mb = .tooBig r ∧ code = 413) ∨
    (∃ k' s e, frame buf k mb = .needHead k' ∧ earlyReject buf = some (code, s, e)) := by
  unfold connStep at h
  split at h
  · rename_i k'' hf
    split at h
    · rename_i c s e hr
      cases h
      exact .inr (.inr (.inr ⟨k'', s, e, hf, hr⟩))
    · cases h
  · rename_i hf; cases h; exact .inl ⟨hf, rfl⟩
  · rename_i c s e hf; cases h; exact .inr (.inl ⟨s, e, hf⟩)
  · rename_i r hf; cases h; exact .inr (.inr (.inl ⟨r, hf, rfl⟩))
  all_goals cases h

/-- **`connStep` is `frame`, cut at `frame`'s positions.** Reading more happens only while no head
is complete (and its first line is not already refused); a pending body comes with exactly the
position the buffer must reach (`bodyStart + Content-Length`); an answered request's body and the
rest of the buffer are cut at `frame`'s `bodyStart`/`bodyEnd`; a chunked body is handed over from
`bodyStart`; and every refusal is one of `frame`'s refusals (431/414, the head's parse error, 413)
or an early refusal of the request line. -/
theorem connStep_spec (buf : ByteArray) (k mb : Nat) :
    (∀ k', connStep buf k mb = .readHead k' → frame buf k mb = .needHead k' ∧ earlyReject buf = none) ∧
    (∀ req need, connStep buf k mb = .readBody req need →
      ∃ bs, frame buf k mb = .needBody req bs ∧ need = bs + req.contentLength) ∧
    (∀ req line body rest, connStep buf k mb = .serve req line body rest →
      ∃ hs he bs be, frame buf k mb = .ready req hs he bs be ∧ body = buf.extract bs be ∧
        rest = buf.extract be buf.size) ∧
    (∀ req line piece, connStep buf k mb = .chunked req line piece →
      ∃ hs he bs, frame buf k mb = .chunked req hs he bs ∧ piece = buf.extract bs buf.size) ∧
    (∀ code ho req line, connStep buf k mb = .refuse code ho req line →
      (frame buf k mb = .tooLarge ∧ code = tooLargeCode buf) ∨
      (∃ s e, frame buf k mb = .bad code s e) ∨
      (∃ r, frame buf k mb = .tooBig r ∧ code = 413) ∨
      (∃ k' s e, frame buf k mb = .needHead k' ∧ earlyReject buf = some (code, s, e))) :=
  ⟨connStep_readHead_inv buf k mb, connStep_readBody_inv buf k mb, connStep_serve_inv buf k mb,
    connStep_chunked_inv buf k mb, connStep_refuse_inv buf k mb⟩

/-- **Scanning only the new bytes gives the same step.** As long as no head ends before the scan
position (the invariant the loop keeps, `frame_needHead_append`), `connStep` from there is
`connStep` from the start. -/
theorem connStep_incremental (buf : ByteArray) (k mb : Nat) (hk : NoEndBefore buf k) :
    connStep buf k mb = connStep buf 0 mb := by
  unfold connStep
  rw [frame_incremental buf k mb hk]

/-- A ready request is not chunked. -/
theorem frame_ready_unchunked (buf : ByteArray) (k mb : Nat) (req : Request) (hs he bs be : Nat)
    (h : frame buf k mb = .ready req hs he bs be) : req.chunked = false := by
  unfold frame at h; dsimp only at h
  split at h
  · split at h <;> simp at h
  · split at h
    · simp at h
    · split at h
      · simp at h
      · split at h
        · simp at h
        · rename_i hc
          split at h
          · simp at h
          · split at h
            · simp at h
            · simp only [Frame.ready.injEq] at h
              obtain ⟨rfl, -⟩ := h
              simpa using hc

/-- What a pending body means: the head ended at `he` (the first empty line), parses to `req`,
is not chunked, and the body is within the limit but not all there. -/
theorem frame_needBody_facts (buf : ByteArray) (k mb : Nat) (req : Request) (bs : Nat)
    (h : frame buf k mb = .needBody req bs) :
    ∃ he, findHeadEndFrom buf (max (skipNL buf 0) k) = some (he, bs) ∧ ¬ he > maxHead ∧
      parseRequest (buf.extract (skipNL buf 0) he).data.toList = .ok req ∧ req.chunked = false ∧
      req.contentLength ≤ mb ∧ buf.size < bs + req.contentLength := by
  unfold frame at h; dsimp only at h
  split at h
  · split at h <;> simp at h
  · rename_i he' bs' hfind
    split at h
    · simp at h
    · rename_i hmax
      split at h
      · simp at h
      · rename_i req' hp
        split at h
        · simp at h
        · rename_i hc
          split at h
          · simp at h
          · rename_i hcl
            split at h
            · rename_i hsz
              simp only [Frame.needBody.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              exact ⟨he', hfind, hmax, hp, by simpa using hc, by omega, hsz⟩
            · simp at h

/-- `frame` says `needHead` only while the buffer is within `maxHead`. -/
theorem frame_needHead_size (buf : ByteArray) (k mb k' : Nat) (h : frame buf k mb = .needHead k') :
    buf.size ≤ maxHead := by
  unfold frame at h; dsimp only at h
  split at h
  · split at h
    · simp at h
    · omega
  · split at h
    · simp at h
    · split at h
      · simp at h
      · split at h
        · simp at h
        · split at h
          · simp at h
          · split at h <;> simp at h

/-! ## 2. No request smuggling: where every request starts and ends -/

/-- **An answered request is exactly the next bytes of the stream, and the next request starts
right after its body.** When the loop answers a request (`serve`), the buffer is that request's
wire (`RequestWire`: empty-line bytes, a head that parses to it, the empty line, then exactly
`Content-Length` body bytes, which are the body the answer gets) followed by `rest`, the bytes
the loop continues with. So the next request is never read from the body's start or from inside
it. -/
theorem connStep_serve_wire (buf : ByteArray) (k mb : Nat) (req : Request) (line : Bytes)
    (body rest : ByteArray) (h : connStep buf k mb = .serve req line body rest) :
    ∃ w, buf.data.toList = w ++ rest.data.toList ∧ RequestWire req body.data.toList w := by
  obtain ⟨hs, he, bs, be, hf, rfl, rfl⟩ := (connStep_spec buf k mb).2.2.1 req line body rest h
  obtain ⟨hsplit, hpre, hsep, hp, hlen, _, hbe, _⟩ := frame_ready buf k mb req hs he bs be hf
  have hc := frame_ready_unchunked buf k mb req hs he bs be hf
  refine ⟨buf.data.toList.take hs ++ buf.data.toList.extract hs he ++
    buf.data.toList.extract he bs ++ buf.data.toList.extract bs be, ?_, ?_⟩
  · rw [ba_extract_end]; exact hsplit
  · refine ⟨buf.data.toList.take hs, buf.data.toList.extract hs he, buf.data.toList.extract he bs,
      hpre, hsep, hp, .inl ⟨hc, ?_, ?_⟩⟩
    · rw [ba_extract_toList]; exact hlen
    · rw [ba_extract_toList]

/-- One piece of a chunked body: what `chunkNext` says is what `chunkFeed` says, and a finished
body's rest is the piece after the bytes the decoder used. -/
theorem chunkNext_spec (limit : Nat) (st : ChunkSt) (total : Nat) (piece : ByteArray) :
    (∀ rest out, chunkNext limit st total piece = (.done rest, out) →
      ∃ used, chunkFeed limit st total piece.data.toList = (.done used, out) ∧
        rest.data.toList = piece.data.toList.drop used) ∧
    (∀ st' t' out, chunkNext limit st total piece = (.more st' t', out) →
      chunkFeed limit st total piece.data.toList = (.more st' t', out)) ∧
    (∀ code out, chunkNext limit st total piece = (.refuse code, out) →
      (code = 400 ∧ (chunkFeed limit st total piece.data.toList).1 = .bad) ∨
      (code = 413 ∧ (chunkFeed limit st total piece.data.toList).1 = .tooBig)) := by
  refine ⟨fun rest out' h => ?_, fun st' t' out' h => ?_, fun code out' h => ?_⟩ <;>
    unfold chunkNext at h <;>
    cases hc : chunkFeed limit st total piece.data.toList with
    | mk v out =>
      rw [hc] at h
      cases v with
      | done used =>
        simp only [Prod.mk.injEq, ChunkNext.done.injEq, reduceCtorEq, false_and] at h
        try (obtain ⟨rfl, rfl⟩ := h; exact ⟨used, rfl, ba_extract_end _ _⟩)
      | more st'' t'' =>
        simp only [Prod.mk.injEq, ChunkNext.more.injEq, reduceCtorEq, false_and] at h
        try (obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h; rfl)
      | bad =>
        simp only [Prod.mk.injEq, ChunkNext.refuse.injEq, reduceCtorEq, false_and] at h
        try (obtain ⟨rfl, rfl⟩ := h; exact .inl ⟨rfl, rfl⟩)
      | tooBig =>
        simp only [Prod.mk.injEq, ChunkNext.refuse.injEq, reduceCtorEq, false_and] at h
        try (obtain ⟨rfl, rfl⟩ := h; exact .inr ⟨rfl, rfl⟩)

/-- `Main.readChunked` over its pieces, from any decoder state: the end it finds is where
`chunkFeed` over the pieces it read, joined, finds it, and its rest is what follows. -/
theorem chunkLoop_feed (limit : Nat) :
    ∀ (ps : List ByteArray) (p : ByteArray) (st : ChunkSt) (total : Nat) (body : Bytes)
      (rest : ByteArray), chunkLoop limit st total (p :: ps) = some (body, rest) →
      ∃ k used, chunkFeed limit st total (p.data.toList ++ (ps.take k).flatMap (·.data.toList)) =
          (.done used, body) ∧
        p.data.toList ++ (ps.take k).flatMap (·.data.toList) =
          (p.data.toList ++ (ps.take k).flatMap (·.data.toList)).take used ++ rest.data.toList := by
  intro ps
  induction ps with
  | nil =>
    intro p st total body rest h
    unfold chunkLoop at h
    generalize hn : chunkNext limit st total p = r at h
    obtain ⟨v, out⟩ := r
    cases v with
    | done rest' =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨used, hf, hr⟩ := (chunkNext_spec limit st total p).1 _ _ hn
      refine ⟨0, used, by simpa using hf, ?_⟩
      simp only [List.take_zero, List.flatMap_nil, List.append_nil]
      rw [hr, List.take_append_drop]
    | more st' t' => simp [chunkLoop] at h
    | refuse c => simp at h
  | cons q qs ih =>
    intro p st total body rest h
    unfold chunkLoop at h
    generalize hn : chunkNext limit st total p = r at h
    obtain ⟨v, out⟩ := r
    cases v with
    | done rest' =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨used, hf, hr⟩ := (chunkNext_spec limit st total p).1 _ _ hn
      refine ⟨0, used, by simpa using hf, ?_⟩
      simp only [List.take_zero, List.flatMap_nil, List.append_nil]
      rw [hr, List.take_append_drop]
    | more st' t' =>
      simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨⟨o, r⟩, hl, rfl, rfl⟩ := h
      obtain ⟨k, used, hf, hsplit⟩ := ih q st' t' o r hl
      have hm := (chunkNext_spec limit st total p).2.1 _ _ _ hn
      have happ := chunkFeed_append limit st total p.data.toList
        (q.data.toList ++ (qs.take k).flatMap (·.data.toList)) st' t' out hm
      rw [hf] at happ
      refine ⟨k + 1, p.data.toList.length + used, ?_, ?_⟩
      · simp only [List.take_succ_cons, List.flatMap_cons]
        rw [happ]; rfl
      · simp only [List.take_succ_cons, List.flatMap_cons]
        rw [List.take_append,
          List.take_of_length_le (show p.data.toList.length ≤ p.data.toList.length + used by omega),
          Nat.add_sub_cancel_left,
          List.append_assoc, ← hsplit]
    | refuse c => simp at h

/-- **A chunked request's body ends exactly where the grammar says, over any pieces.** If the loop
hands over a chunked body (`chunked`) and `Main.readChunked` then finishes it after reading the
pieces `ps` (`chunkLoop` from the bytes after the head), the buffer followed by the pieces it read
is the request's wire (a head that parses to it, the empty line, a well-formed chunked encoding
whose data is the body) followed by `rest`, the bytes the loop continues with. -/
theorem connStep_chunked_wire (buf : ByteArray) (k mb : Nat) (req : Request) (line : Bytes)
    (piece : ByteArray) (h : connStep buf k mb = .chunked req line piece)
    (ps : List ByteArray) (body : Bytes) (rest : ByteArray)
    (hl : chunkLoop mb .start 0 (piece :: ps) = some (body, rest)) :
    ∃ j w, buf.data.toList ++ (ps.take j).flatMap (·.data.toList) = w ++ rest.data.toList ∧
      RequestWire req body w := by
  obtain ⟨hs, he, bs, hf, rfl⟩ := (connStep_spec buf k mb).2.2.2.1 req line piece h
  obtain ⟨hsplit, hpre, hsep, hp, hc, _, _⟩ := frame_chunked buf k mb req hs he bs hf
  obtain ⟨j, used, hfeed, hcut⟩ := chunkLoop_feed mb ps (buf.extract bs buf.size) .start 0 body rest hl
  obtain ⟨_, _, cs, zs, x, tr, hok, htake, hbody⟩ := chunkFeed_sound mb _ body used hfeed
  refine ⟨j, buf.data.toList.take hs ++ buf.data.toList.extract hs he ++
    buf.data.toList.extract he bs ++ chunkedWire cs zs x tr, ?_, ?_⟩
  · rw [ba_extract_end] at hcut htake
    have e1 : buf.data.toList ++ (ps.take j).flatMap (·.data.toList) =
        (buf.data.toList.take hs ++ buf.data.toList.extract hs he ++ buf.data.toList.extract he bs) ++
          (buf.data.toList.drop bs ++ (ps.take j).flatMap (·.data.toList)) := by
      conv => lhs; rw [hsplit]
      simp only [List.append_assoc]
    rw [e1, hcut, htake]
    simp only [List.append_assoc]
  · exact ⟨buf.data.toList.take hs, buf.data.toList.extract hs he, buf.data.toList.extract he bs,
      hpre, hsep, hp, .inr ⟨hc, cs, zs, x, tr, hok, hbody, rfl⟩⟩

/-- One request taken by `connTake` is the next bytes of the buffer. -/
theorem connTake_wire (mb : Nat) (buf : ByteArray) (r : Request) (b : Bytes) (rest : ByteArray)
    (h : connTake mb buf = some (r, b, rest)) :
    ∃ w, buf.data.toList = w ++ rest.data.toList ∧ RequestWire r b w := by
  unfold connTake at h
  generalize hs : connStep buf 0 mb = s at h
  cases s with
  | serve req line body rest' =>
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact connStep_serve_wire buf 0 mb _ line body _ hs
  | chunked req line piece =>
    simp only at h
    split at h
    · rename_i rest' out hn
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨h1, h2, h3⟩ := h
      have hl : chunkLoop mb .start 0 [piece] = some (out, rest') := by
        simp [chunkLoop, hn]
      obtain ⟨j, w, hw, hr⟩ := connStep_chunked_wire buf 0 mb req line piece hs [] out rest' hl
      subst h1 h2 h3
      exact ⟨w, by simpa using hw, hr⟩
    · simp at h
  | _ => simp at h

/-- **Pipelined requests are answered in order, each from exactly its own bytes** (RFC 9112 §9.3.2,
CWE-444). Whatever a client sends on one connection, the requests the loop answers (while each
answer keeps the connection open) are, in order, consecutive wires of the byte stream: the first
request's wire, then the second's right after it, and so on, followed by the bytes not yet
taken. Each wire is a head that parses to the request, the empty line, and the body as its own
framing delimits it (exactly `Content-Length` bytes, or a well-formed chunked encoding), so no
part of one request's body is ever read as a request. -/
theorem pipeline_sound (mb : Nat) :
    ∀ (n : Nat) (buf : ByteArray),
      PipelineWire (pipeline mb n buf).1 buf.data.toList (pipeline mb n buf).2.data.toList := by
  intro n
  induction n with
  | zero => intro buf; simp [pipeline, PipelineWire]
  | succ n ih =>
    intro buf
    cases ht : connTake mb buf with
    | none => simp [pipeline, ht, PipelineWire]
    | some x =>
      obtain ⟨r, b, rest⟩ := x
      simp only [pipeline, ht, PipelineWire]
      obtain ⟨w, hw, hr⟩ := connTake_wire mb buf r b rest ht
      exact ⟨w, rest.data.toList, hw, hr, ih rest⟩

/-- **A pending body is waited for, then the same request is answered with exactly it.** When the
loop must read a `Content-Length` body (`readBody req need`), it reads until the buffer holds
`need` bytes; whatever bytes arrive, stepping again from the start answers the same request, with
the body ending exactly at `need` and the next request starting there. -/
theorem connStep_readBody_append (buf d : ByteArray) (k mb : Nat) (req : Request) (need : Nat)
    (hk : NoEndBefore buf k) (h : connStep buf k mb = .readBody req need)
    (hn : need ≤ (buf ++ d).size) :
    ∃ line, connStep (buf ++ d) 0 mb =
      .serve req line ((buf ++ d).extract (need - req.contentLength) need)
        ((buf ++ d).extract need (buf ++ d).size) := by
  rw [connStep_incremental buf k mb hk] at h
  obtain ⟨bs, hf, rfl⟩ := (connStep_spec buf 0 mb).2.1 req need h
  obtain ⟨he, hfind, hmax, hp, hc, hcl, hsz⟩ := frame_needBody_facts buf 0 mb req bs hf
  have hfirst := findHeadEndFrom_first buf _ _ rfl he bs hfind
  have hb := headEndAt_bound buf he bs hfirst.2.2.1
  have hsk0 := skipNL_spec buf 0
  have hag := agree_append buf d
  have hsk : skipNL (buf ++ d) 0 = skipNL buf 0 :=
    skipNL_agree buf _ buf.size hag 0 (by rw [Nat.max_zero] at hfirst; omega)
  have hfind' := findHeadEndFrom_agree buf _ buf.size hag _ _ rfl he bs hfind hb.2
  have hex := extract_agree buf (buf ++ d) buf.size (skipNL buf 0) he hag (by omega)
  have hsz' : ¬ (buf ++ d).size < bs + req.contentLength := by omega
  have hframe : frame (buf ++ d) 0 mb =
      .ready req (skipNL buf 0) he bs (bs + req.contentLength) := by
    unfold frame
    dsimp only
    rw [hsk, hfind']
    dsimp only
    rw [if_neg hmax]
    have hp' : parseRequest ((buf ++ d).extract (skipNL buf 0) he).data.toList = .ok req := by
      rw [← hex]; exact hp
    rw [hp']
    simp [hc, hsz', Nat.not_lt.mpr hcl]
    all_goals (have : (buf ++ d).size = buf.size + d.size := ByteArray.size_append; omega)
  refine ⟨firstLine ((buf ++ d).extract (skipNL buf 0) he), ?_⟩
  unfold connStep
  rw [hframe]
  simp

/-! ## 3. Conflicting framing is refused, and every refusal closes -/

theorem parseVersion_error (v : Bytes) (e : Nat) (h : parseVersion v = .error e) :
    e = 505 ∨ e = 400 := by
  unfold parseVersion at h
  split at h
  · split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h; exact .inl rfl
        · cases h; exact .inr rfl
  · cases h; exact .inr rfl

theorem parseTarget_error (t : Bytes) (e : Nat) (h : parseTarget t = .error e) :
    e = 414 ∨ e = 400 := by
  unfold parseTarget at h
  split at h
  · cases h; exact .inl rfl
  · split at h
    · cases h; exact .inr rfl
    · split at h
      · cases h
      · split at h
        · dsimp only at h
          split at h
          · cases h
          · cases h; exact .inr rfl
        · cases h; exact .inr rfl

theorem parseContentLength_error (hs : List (Bytes × Bytes)) (e : Nat)
    (h : parseContentLength hs = .error e) : e = 400 := by
  unfold parseContentLength at h
  split at h
  · cases h
  · split at h
    · cases h; rfl
    · split at h
      · cases h
      · cases h; rfl

theorem parseHost_error (minor : Nat) (t : Option Bytes) (hs : List (Bytes × Bytes)) (e : Nat)
    (h : parseHost minor t hs = .error e) : e = 400 := by
  unfold parseHost at h
  split at h
  · split at h
    · cases h; rfl
    · cases h
  · split at h
    · cases h; rfl
    · cases h
  · cases h; rfl

/-- **Every status a refused head gets closes the connection**: `parseRequest`'s errors are 400,
414, 501 and 505, all in `closesStream`. -/
theorem parseRequest_error_closes (head : Bytes) (e : Nat) (h : parseRequest head = .error e) :
    e ∈ closesStream := by
  have h400 : (400 : Nat) ∈ closesStream := by decide
  have h414 : (414 : Nat) ∈ closesStream := by decide
  have h501 : (501 : Nat) ∈ closesStream := by decide
  have h505 : (505 : Nat) ∈ closesStream := by decide
  unfold parseRequest at h
  split at h
  · cases h; exact h400
  · split at h
    · split at h
      · cases h; exact h400
      · split at h
        · rename_i e' hv; cases h
          rcases parseVersion_error _ _ hv with rfl | rfl <;> assumption
        · split at h
          · rename_i e' ht; cases h
            rcases parseTarget_error _ _ ht with rfl | rfl <;> assumption
          · split at h
            · cases h; exact h400
            · split at h
              · rename_i e' hb; cases h
                exact ((bodyFraming_refusals _ _).2.2.2 _ hb).2
              · split at h
                · cases h; exact h400
                · split at h
                  · rename_i e' hc; cases h
                    rw [parseContentLength_error _ _ hc]; exact h400
                  · split at h
                    · rename_i e' hh; cases h
                      rw [parseHost_error _ _ _ _ hh]; exact h400
                    · split at h
                      · cases h
                      · cases h; exact h400
    · cases h; exact h400

theorem requestLineError_closes (line : Bytes) (e : Nat) (h : requestLineError line = some e) :
    e ∈ closesStream := by
  unfold requestLineError at h
  split at h
  · split at h
    · cases h; decide
    · split at h
      · rename_i e' hv; cases h
        rcases parseVersion_error _ _ hv with rfl | rfl <;> decide
      · split at h
        · rename_i e' ht; cases h
          rcases parseTarget_error _ _ ht with rfl | rfl <;> decide
        · cases h
  · cases h; decide

/-- **Every refusal closes the connection.** A step that refuses (`refuse`) answers with a status
in `closesStream` (400, 413, 414, 431, 501, 505), and the step has no rest to continue with: the
shell sends the error page with `Connection: close` and closes. -/
theorem connStep_refuse_closes (buf : ByteArray) (k mb : Nat) (code : Nat) (ho : Bool)
    (req : Option Request) (line : Bytes) (h : connStep buf k mb = .refuse code ho req line) :
    code ∈ closesStream := by
  rcases (connStep_spec buf k mb).2.2.2.2 code ho req line h with
    ⟨_, rfl⟩ | ⟨s, e, hb⟩ | ⟨r, _, rfl⟩ | ⟨k', s, e, _, he⟩
  · rcases (tooLargeCode_spec buf).1 with h1 | h1 <;> rw [h1] <;> decide
  · exact parseRequest_error_closes _ _ (frame_bad_parse buf k mb code s e hb)
  · decide
  · exact requestLineError_closes _ _ (earlyReject_spec buf code s e he).2.2.2

/-- Two `Content-Length` values that differ are refused. -/
theorem parseContentLength_conflict (hs : List (Bytes × Bytes)) (a b : Bytes)
    (ha : a ∈ headerVals hs b!"content-length") (hb : b ∈ headerVals hs b!"content-length")
    (hne : a ≠ b) : parseContentLength hs = .error 400 := by
  unfold parseContentLength
  generalize headerVals hs b!"content-length" = vs at ha hb
  cases vs with
  | nil => simp at ha
  | cons v rest =>
    simp only
    cases parseNat? v with
    | none => rfl
    | some n =>
      have hall : rest.all (· == v) = false := by
        rw [Bool.eq_false_iff]
        intro hall
        rw [List.all_eq_true] at hall
        have ea : a = v := by
          rcases List.mem_cons.mp ha with e | e
          · exact e
          · simpa using hall a e
        have eb : b = v := by
          rcases List.mem_cons.mp hb with e | e
          · exact e
          · simpa using hall b e
        exact hne (ea.trans eb.symm)
      simp [hall]

/-- **Conflicting framing is 400** (RFC 9112 §6.3, CWE-444). A head whose request line and field
lines are well-formed, but which carries both `Transfer-Encoding` and `Content-Length`, or two
`Content-Length` values that differ, is refused with 400. -/
theorem parseRequest_conflict_400 (head line : Bytes) (rest : List Bytes) (m t v : Bytes)
    (minor : Nat) (x : Option Bytes × Bytes × Option Bytes) (fields : List (Bytes × Bytes))
    (hl : headLines head = line :: rest) (hs : splitOnByte 32 line = [m, t, v])
    (hm : isToken m = true) (hv : parseVersion v = .ok minor) (ht : parseTarget t = .ok x)
    (hf : parseFields rest = some fields)
    (hc : (headerVals fields b!"transfer-encoding" ≠ [] ∧ headerVals fields b!"content-length" ≠ []) ∨
      (∃ a b, a ∈ headerVals fields b!"content-length" ∧ b ∈ headerVals fields b!"content-length" ∧
        a ≠ b)) :
    parseRequest head = .error 400 := by
  have hcl : headerVals fields b!"content-length" ≠ [] := by
    rcases hc with ⟨_, h⟩ | ⟨a, _, ha, _, _⟩
    · exact h
    · intro e; rw [e] at ha; simp at ha
  obtain ⟨x1, x2, x3⟩ := x
  unfold parseRequest
  rw [hl]
  simp only [hs, hm, Bool.not_true, Bool.false_eq_true, if_false, hv, ht, hf]
  by_cases hte : headerVals fields b!"transfer-encoding" = []
  · rcases hc with ⟨h, _⟩ | ⟨a, b, ha, hb, hne⟩
    · exact absurd hte h
    · have hbf : bodyFraming minor fields = .ok false := by simp [bodyFraming, hte]
      rw [hbf]
      simp only
      split
      · rfl
      · rw [parseContentLength_conflict fields a b ha hb hne]
  · rw [(bodyFraming_refusals minor fields).2.1 hte hcl]

/-- **A head refused by `parseRequest` is refused by the loop with that status.** When the first
empty line of the buffer (from the request's start) ends a head of at most `maxHead` bytes that
`parseRequest` refuses with `c`, the step is `refuse c`: nothing of it is answered, and the
connection is closed. -/
theorem connStep_bad (buf : ByteArray) (k mb he bs c : Nat)
    (hf : findHeadEndFrom buf (max (skipNL buf 0) k) = some (he, bs)) (hle : he ≤ maxHead)
    (hp : parseRequest (buf.extract (skipNL buf 0) he).data.toList = .error c) :
    connStep buf k mb = .refuse c false none (firstLine (buf.extract (skipNL buf 0) he)) := by
  have hframe : frame buf k mb = .bad c (skipNL buf 0) he := by
    unfold frame
    dsimp only
    rw [hf]
    dsimp only
    rw [if_neg (by omega), hp]
  unfold connStep
  rw [hframe]

/-! ## 4. Resource bounds -/

/-- **What the loop holds in memory and how long it waits.** Before each read of a head the
buffer is at most `maxHead` (32 KiB; one read adds at most 64 KiB); a pending body is waited for
only up to `bodyStart + Content-Length`, at most `maxHead + 3 + client_max_body_size`; an answered
body is exactly `Content-Length` bytes, within the limit; a chunked body counts the declared size
of the chunk being read against the limit before its data arrives. A head must arrive within
60 s (`client_header_timeout`) on a new connection and within `keepalive_timeout` on a kept one;
each body read within 60 s (`client_body_timeout`); each write within 60 s (`send_timeout`). -/
theorem conn_bounds (buf : ByteArray) (k mb : Nat) (h : HttpConf) :
    (∀ k', connStep buf k mb = .readHead k' → buf.size ≤ maxHead) ∧
    (∀ req need, connStep buf k mb = .readBody req need →
      buf.size < need ∧ need ≤ maxHead + 3 + mb ∧ req.contentLength ≤ mb) ∧
    (∀ req line body rest, connStep buf k mb = .serve req line body rest →
      body.size = req.contentLength ∧ req.contentLength ≤ mb) ∧
    (∀ limit st total piece st' t' out, chunkNext limit st total piece = (.more st' t', out) →
      t' + st'.pending ≤ limit) ∧
    maxHead = 32768 ∧ maxBodyBuffered = 67108864 ∧
    headTimeoutMs h true = 60000 ∧ headTimeoutMs h false = h.keepaliveTimeout * 1000 ∧
    clientBodyTimeoutMs = 60000 ∧ sendTimeoutMs = 60000 ∧ upstreamTimeoutMs = 60000 := by
  refine ⟨fun k' hr => ?_, fun req need hr => ?_, fun req line body rest hr => ?_,
    fun limit st total piece st' t' out hn => ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact frame_needHead_size buf k mb k' ((connStep_spec buf k mb).1 k' hr).1
  · obtain ⟨bs, hf, rfl⟩ := (connStep_spec buf k mb).2.1 req need hr
    obtain ⟨he, hfind, hmax, _, _, hcl, hsz⟩ := frame_needBody_facts buf k mb req bs hf
    have hfirst := findHeadEndFrom_first buf _ _ rfl he bs hfind
    have hr := headEndAt_range buf he bs hfirst.2.2.1
    exact ⟨hsz, by omega, hcl⟩
  · obtain ⟨hs, he, bs, be, hf, rfl, rfl⟩ := (connStep_spec buf k mb).2.2.1 req line body rest hr
    obtain ⟨_, _, _, _, hlen, hcl, hbe, _⟩ := frame_ready buf k mb req hs he bs be hf
    refine ⟨?_, hcl⟩
    rw [size_eq, ba_extract_toList]; exact hlen
  · exact ((chunkFeed_limit limit st total piece.data.toList).1 st' t' out
      ((chunkNext_spec limit st total piece).2.1 st' t' out hn)).2

/-! ## 5. The upstream's response head -/

/-- **The upstream's head ends at the first empty line, and is bounded.** When `upHeadStep` finds
a head, the bytes read are that head (at most `maxHead` bytes, with no empty line ending it before,
counted from the scan position), the empty line (LF LF or LF CR LF), and the rest, which is
where the body (or the next interim answer) starts. While it needs more, the bytes read are at
most `maxHead`. -/
theorem upHeadStep_spec (buf : ByteArray) (k : Nat) :
    (∀ h rest, upHeadStep buf k = .head h rest →
      ∃ sep, buf.data.toList = h.data.toList ++ sep ++ rest.data.toList ∧
        (sep = [10, 10] ∨ sep = [10, 13, 10]) ∧ h.size ≤ maxHead ∧
        ∀ j, k ≤ j → j < h.size → headEndAt buf j = none) ∧
    (∀ k', upHeadStep buf k = .more k' →
      buf.size ≤ maxHead ∧ k' = buf.size - min buf.size 2 ∧
        ∀ j, k ≤ j → j < buf.size → headEndAt buf j = none) := by
  unfold upHeadStep
  constructor
  · intro h rest hs
    split at hs
    · rename_i hl e hfind
      split at hs
      · cases hs
      · rename_i hmax
        simp only [UpHeadStep.head.injEq] at hs
        obtain ⟨rfl, rfl⟩ := hs
        obtain ⟨h1, h2, h3, h4⟩ := findHeadEndFrom_first buf _ _ rfl hl e hfind
        have hb := headEndAt_bound buf hl e h3
        have hsz : (buf.extract 0 hl).size = hl := by rw [ba_size_extract _ _ _ (by omega)]; omega
        refine ⟨buf.data.toList.extract hl e, ?_, headEndAt_sep buf hl e h3, by omega,
          fun j hj1 hj2 => h4 j hj1 (by omega)⟩
        rw [ba_extract_toList, ba_extract_end]
        have hsplit := list_split5 buf.data.toList 0 hl e e (Nat.zero_le _) (by omega) (Nat.le_refl _)
        simp only [List.take_zero, List.nil_append, List.extract_eq_take_drop, List.drop_zero,
          List.drop_take_self, List.append_nil, Nat.sub_self, Nat.sub_zero] at hsplit ⊢
        exact hsplit
    · split at hs <;> cases hs
  · intro k' hs
    split at hs
    · split at hs <;> cases hs
    · rename_i hnone
      split at hs
      · cases hs
      · rename_i hmax
        simp only [UpHeadStep.more.injEq] at hs
        exact ⟨by omega, hs.symm, fun j hj1 hj2 =>
          findHeadEndFrom_none buf _ _ rfl hnone j hj1 hj2⟩

/-- **Scanning only the new upstream bytes finds the same head.** If no head ends before `k` and
`upHeadStep` says `more k'`, then after any further bytes no head ends before `k'`; and with that
invariant, looking from `k` is looking from the start. The shell starts each head at 0. -/
theorem upHeadStep_incremental (buf d : ByteArray) (k : Nat)
    (hk : ∀ j, j < k → headEndAt buf j = none) :
    upHeadStep buf k = upHeadStep buf 0 ∧
    (∀ k', upHeadStep buf k = .more k' → ∀ j, j < k' → headEndAt (buf ++ d) j = none) := by
  have hnone_at : ∀ i, buf.size ≤ i → findHeadEndFrom buf i = none := by
    intro i hi; rw [findHeadEndFrom, if_neg (by omega)]
  have hskip : findHeadEndFrom buf 0 = findHeadEndFrom buf k := by
    by_cases hkb : k ≤ buf.size
    · exact findHeadEndFrom_skip buf (k - 0) 0 k rfl (Nat.zero_le _) (fun x _ hx => hk x hx)
    · rw [findHeadEndFrom_skip buf (buf.size - 0) 0 buf.size rfl (Nat.zero_le _)
        (fun x _ hx => hk x (by omega)), hnone_at _ (Nat.le_refl _), hnone_at _ (by omega)]
  refine ⟨by unfold upHeadStep; rw [hskip], fun k' hm j hj => ?_⟩
  obtain ⟨_, rfl, hnone⟩ := (upHeadStep_spec buf k).2 k' hm
  have hj2 : j + 2 < buf.size := by omega
  rw [headEndAt_append buf d j hj2]
  by_cases hjk : j < k
  · exact hk j hjk
  · exact hnone j (by omega) (by omega)

/-! ## 6. The upstream's body: the client connection stays in step -/

theorem relay_idle (st : RelaySt) (h : st.waiting = false) :
    ∀ ps, RelaySt.run st ps = (st, [])
  | [] => rfl
  | _ :: _ => by simp [RelaySt.run, h]

/-- **A counted relay sends exactly the first `n` bytes, and is complete exactly when they all
came.** Whatever pieces the upstream's bytes arrive in. -/
theorem relay_counted_run :
    ∀ (ps : List ByteArray) (n : Nat), 0 < n →
      (RelaySt.run (.counted n) ps).2 = (ps.flatMap (·.data.toList)).take n ∧
      ((RelaySt.run (.counted n) ps).1 = .finished ↔ n ≤ (ps.flatMap (·.data.toList)).length)
  | [], n, hn => by simp [RelaySt.run]; omega
  | d :: ds, n, hn => by
    have hsz := size_eq d
    simp only [RelaySt.run, RelaySt.waiting, if_true, RelaySt.feed, RelayOut.bytes,
      List.flatMap_cons, List.length_append]
    have hk : relayTake n d.size = min n d.data.toList.length := by rw [hsz]; rfl
    rw [hk]
    by_cases hle : n ≤ d.data.toList.length
    · rw [Nat.min_eq_left hle, if_pos (Nat.le_refl n), relay_idle .finished rfl]
      refine ⟨?_, ⟨fun _ => by omega, fun _ => rfl⟩⟩
      rw [List.append_nil, List.take_append_of_le_length hle]
    · rw [Nat.min_eq_right (by omega), if_neg hle]
      obtain ⟨ih1, ih2⟩ := relay_counted_run ds (n - d.data.toList.length) (by omega)
      refine ⟨?_, ?_⟩
      · rw [ih1, List.take_append, List.take_of_length_le (Nat.le_refl _),
          List.take_of_length_le (show d.data.toList.length ≤ n by omega)]
      · rw [ih2]; constructor <;> intro h <;> omega

/-- The chunked state a decoder state is relayed as. -/
def liftChunk (s : ChunkSt) : RelaySt :=
  if s = .done then .finished else if s = .err then .broken else .chunks s

theorem stopped_iff (s : ChunkSt) : s.stopped = true ↔ s = .done ∨ s = .err := by
  cases s <;> simp [ChunkSt.stopped]

/-- A chunked relay over pieces is the strict decoder over their bytes joined. -/
theorem relay_chunks_eq :
    ∀ (ps : List ByteArray) (st : ChunkSt), st.stopped = false →
      RelaySt.run (.chunks st) ps =
        (liftChunk (chunkGo st (ps.flatMap (·.data.toList))).1,
          (chunkGo st (ps.flatMap (·.data.toList))).2.1)
  | [], st, hs => by
    have h1 : st ≠ .done := fun e => by rw [e] at hs; simp [ChunkSt.stopped] at hs
    have h2 : st ≠ .err := fun e => by rw [e] at hs; simp [ChunkSt.stopped] at hs
    simp [RelaySt.run, chunkGo, liftChunk, h1, h2]
  | d :: ds, st, hs => by
    simp only [RelaySt.run, RelaySt.waiting, if_true, RelaySt.feed, RelayOut.bytes,
      List.flatMap_cons, feed_eq_go]
    generalize hg : chunkGo st d.data.toList = g
    obtain ⟨s', out, n⟩ := g
    simp only
    by_cases hd : s' = .done
    · subst hd
      rw [if_pos rfl, relay_idle .finished rfl, go_append_stopped _ _ _ (by rw [hg]; rfl), hg]
      simp [liftChunk]
    · rw [if_neg hd]
      by_cases he : s' = .err
      · subst he
        rw [if_pos rfl, relay_idle .broken rfl, go_append_stopped _ _ _ (by rw [hg]; rfl), hg]
        simp [liftChunk]
      · rw [if_neg he]
        have hns : s'.stopped = false := by
          cases hst : s'.stopped
          · rfl
          · exact absurd ((stopped_iff s').mp hst) (fun h => h.elim hd he)
        have hlen : (chunkGo st d.data.toList).2.2 = d.data.toList.length := by
          rcases go_len d.data.toList st with h | h
          · exact h
          · rw [hg] at h; rw [hns] at h; simp at h
        rw [relay_chunks_eq ds s' hns, go_append_full _ _ _ hlen, hg]

/-- **A chunked upstream body is decoded by the strict decoder of request bodies.** If the relay
finishes, the upstream's bytes start with a well-formed chunked encoding (as R34 defines it) and
the client got exactly its data; and every upstream body that starts with a well-formed encoding
finishes the relay with exactly its data, whatever follows it and however it is split into reads.
A malformed encoding never finishes (the relay ends incomplete, and the client connection is
closed). -/
theorem relay_chunks_run (ps : List ByteArray) :
    (∀ sent, RelaySt.run (.chunks .start) ps = (.finished, sent) →
      ∃ cs zs x tr rest, chunkedOk cs zs x tr = true ∧
        ps.flatMap (·.data.toList) = chunkedWire cs zs x tr ++ rest ∧ sent = cs.flatMap Chunk.data) ∧
    (∀ cs zs x tr rest, chunkedOk cs zs x tr = true →
      ps.flatMap (·.data.toList) = chunkedWire cs zs x tr ++ rest →
      RelaySt.run (.chunks .start) ps = (.finished, cs.flatMap Chunk.data)) := by
  have hs : ChunkSt.start.stopped = false := rfl
  rw [relay_chunks_eq ps .start hs]
  constructor
  · intro sent h
    generalize hg : chunkGo ChunkSt.start (ps.flatMap (·.data.toList)) = g at h
    obtain ⟨s, o, u⟩ := g
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, rfl⟩ := h
    have hd : s = .done := by
      unfold liftChunk at h1; split at h1
      · assumption
      · split at h1 <;> cases h1
    subst hd
    obtain ⟨cs, zs, x, tr, hok, htake, hbody⟩ := go_done_sound _ _ _ hg
    refine ⟨cs, zs, x, tr, (ps.flatMap (·.data.toList)).drop u, hok, ?_, hbody⟩
    rw [← htake, List.take_append_drop]
  · intro cs zs x tr rest hok hw
    rw [hw, go_chunked cs zs x tr hok rest]
    simp [liftChunk]

/-- **The client connection stays open only after a body whose end its head announced.** After a
proxied answer the connection is kept (`keepAfter`, with the framing delimited and the relay
complete) only when the response has no body (`UpFrame.none`, or HEAD) and none was sent, or its
head said `Content-Length: n` (`clientFields`, R31) and exactly the first `n` bytes of the
upstream's body were sent. A chunked or close-delimited relay, a short body, or a malformed one
always closes the connection, so a malicious upstream cannot make the client read part of one
response as the next. -/
theorem relay_keep_framed (head : Bool) (fr : UpFrame) (ps : List ByteArray) (ka : Nat)
    (req : Request) (code : Nat)
    (hk : keepAfter ka req code
      (fr.delimited && (RelaySt.run (RelaySt.start (relayMode head fr)) ps).1.complete) = true) :
    ((fr = .none ∨ head = true) ∧ (RelaySt.run (RelaySt.start (relayMode head fr)) ps).2 = []) ∨
    (∃ n, fr = .length n ∧ head = false ∧
      (RelaySt.run (RelaySt.start (relayMode head fr)) ps).2 = (ps.flatMap (·.data.toList)).take n ∧
      (RelaySt.run (RelaySt.start (relayMode head fr)) ps).2.length = n) := by
  have hc : fr.delimited = true ∧
      (RelaySt.run (RelaySt.start (relayMode head fr)) ps).1.complete = true := by
    simp only [keepAfter, Bool.and_eq_true] at hk; exact hk.2
  cases fr with
  | none =>
    left; refine ⟨.inl rfl, ?_⟩
    simp [relayMode, RelaySt.start, relay_idle .finished rfl]
  | close => simp [UpFrame.delimited] at hc
  | chunked => simp [UpFrame.delimited] at hc
  | length n =>
    cases head with
    | true =>
      left; refine ⟨.inr rfl, ?_⟩
      simp [relayMode, RelaySt.start, relay_idle .finished rfl]
    | false =>
      right
      refine ⟨n, rfl, rfl, ?_⟩
      simp only [relayMode, Bool.false_eq_true, if_false, RelaySt.start] at hc ⊢
      by_cases hn : n = 0
      · subst hn; simp [relay_idle .finished rfl]
      · simp only [beq_iff_eq, hn, if_false] at hc ⊢
        obtain ⟨h1, h2⟩ := relay_counted_run ps n (by omega)
        have hfin : (RelaySt.run (.counted n) ps).1 = .finished := by
          have h2 := hc.2
          revert h2; cases (RelaySt.run (.counted n) ps).1 <;> simp [RelaySt.complete]
        refine ⟨h1, ?_⟩
        rw [h1, List.length_take]
        have := h2.mp hfin
        omega

/-- **A close-delimited relay sends everything and is never complete; nothing to relay sends
nothing.** -/
theorem relay_close_nothing (ps : List ByteArray) :
    RelaySt.run .toClose ps = (.toClose, ps.flatMap (·.data.toList)) ∧
    RelaySt.run .finished ps = (.finished, []) := by
  refine ⟨?_, relay_idle .finished rfl ps⟩
  induction ps with
  | nil => rfl
  | cons d ds ih =>
    simp only [RelaySt.run, RelaySt.waiting, if_true, RelaySt.feed, RelayOut.bytes, ih,
      List.flatMap_cons]
    rw [size_eq, List.take_length]

/-! ## 7. What the shell takes from outside -/

/-- **The client address is the TCP peer, read from the socket.** `clientOf` turns the socket
address `getPeerName` reports into the address `allow`/`deny` compare (IPv4 as a 32-bit number,
IPv6 as a 128-bit one, most significant byte first); it has no request input, so no request field
(`X-Forwarded-For`, `X-Real-IP`, `Forwarded`) can change it. -/
theorem clientOf_spec :
    (∀ a : Std.Net.SocketAddressV4,
      clientOf (.v4 a) = .v4 (digitsVal 256 (a.addr.octets.toList.map (·.toNat)))) ∧
    (∀ a : Std.Net.SocketAddressV6,
      clientOf (.v6 a) = .v6 (digitsVal 65536 (a.addr.segments.toList.map (·.toNat)))) ∧
    clientOf (.v4 { addr := ⟨#v[127, 0, 0, 1]⟩, port := 8080 }) = .v4 0x7f000001 ∧
    clientOf (.v4 { addr := ⟨#v[10, 1, 2, 3]⟩, port := 1 }) = .v4 0x0a010203 ∧
    clientOf (.v6 { addr := ⟨#v[0, 0, 0, 0, 0, 0, 0, 1]⟩, port := 1 }) = .v6 1 :=
  ⟨fun _ => rfl, fun _ => rfl, by decide, by decide, by decide⟩

/-- **`$server_name` comes from the configuration, and the client from the socket.** The
variables the shell answers with (`requestVars`) give `$server_name` as the chosen server's
primary name, `$request_uri` as the request's `originTarget`, `$remote_addr` as the peer's text,
and `client` (what `allow`/`deny` check) as the peer's address; the client and `$remote_addr`
are the same for every request on the connection, whatever its fields say. -/
theorem requestVars_spec (port : Nat) (peer : Bytes) (client : ClientAddr) (scheme : Bytes)
    (req : Request) (sv : Server) :
    (requestVars port peer client scheme req sv).lookup b!"server_name" = some sv.primaryName ∧
    (requestVars port peer client scheme req sv).lookup b!"request_uri" = some req.originTarget ∧
    (requestVars port peer client scheme req sv).lookup b!"remote_addr" = some peer ∧
    (requestVars port peer client scheme req sv).serverName = sv.primaryName ∧
    ∀ req', (requestVars port peer client scheme req' sv).client = client ∧
      (requestVars port peer client scheme req' sv).remoteAddr = peer := by
  refine ⟨?_, ?_, ?_, rfl, fun _ => ⟨rfl, rfl⟩⟩ <;> simp [requestVars, Vars.lookup]

/-- **Every hop of the answer sees the request's variables for the chosen server.** `serveRequest`
answers with `vars sv` for the server `sv` it selected, and each hop changes only `$uri`, `$args`
and the method: the client address the hop's `allow`/`deny` check (`routeAuth`) sees,
`$server_name` and `$request_uri` are those of `vars sv`. -/
theorem serveRequest_vars (h : HttpConf) (port : Nat) (req : Request) (vars : Server → Vars)
    (users : Bytes → List (Bytes × Bytes)) (sv : Server) (np : NPath)
    (hs : selectServer h.servers port req.host = some sv) (hn : normalizePath req.path = some np) :
    serveRequest h port req vars users =
      serveLoop { h, sv, req, v0 := vars sv, port, users,
                  authz := header? req.headers b!"authorization" }
        maxHops np req.query req.method none ∧
    ∀ (c : ServeCtx) np q m, c.hop np q m =
        routeAuth c.h c.sv { c.req with method := m, query := q } (c.vars np q m) np c.users c.authz ∧
      (c.vars np q m).client = c.v0.client ∧ (c.vars np q m).serverName = c.v0.serverName ∧
      (c.vars np q m).requestUri = c.v0.requestUri :=
  ⟨by simp [serveRequest, hs, hn], fun _ _ _ _ => ⟨rfl, rfl, rfl, rfl⟩⟩

/-- **The user file is read whole, in order.** `parseUsers` of a file is the entries of its lines
in file order (a line break splits it into the entries before and after), so R16's "first entry
for a user wins" is the first such line of the file. -/
theorem parseUsers_lines (a b : Bytes) : parseUsers (a ++ 10 :: b) = parseUsers a ++ parseUsers b := by
  unfold parseUsers
  rw [splitOnByte_append_sep_r, List.filterMap_append]

/-- **The users of a location are its user file's entries, or nobody.** `usersFor` over the table
the shell builds from the files it read (`userTable`) gives the entries of the file at that path
(`parseUsers` of its bytes, in order); for a file that could not be read it gives no entries, and
then no credentials pass (`basicOk []` is false). -/
theorem usersFor_userTable (files : List (Bytes × Bytes)) (p : Bytes) :
    usersFor (userTable files) p = ((files.lookup p).map parseUsers).getD [] ∧
    (files.lookup p = none → ∀ authz, basicOk (usersFor (userTable files) p) authz = false) := by
  have key : usersFor (userTable files) p = ((files.lookup p).map parseUsers).getD [] := by
    induction files with
    | nil => rfl
    | cons f fs ih =>
      obtain ⟨q, t⟩ := f
      unfold usersFor userTable at ih ⊢
      simp only [List.map_cons, List.lookup_cons]
      by_cases hq : p = q
      · subst hq; simp
      · have : (p == q) = false := by simpa using hq
        simp only [this]
        exact ih
  refine ⟨key, fun hn authz => ?_⟩
  rw [key, hn]
  simp only [Option.map_none, Option.getD_none]
  cases hb : basicOk [] authz
  · rfl
  · obtain ⟨_, _, _, _, pre, _, _, _, he, _, _⟩ := (basicOk_exact [] authz).mp hb
    cases pre <;> simp at he

/-- **The TLS identity belongs to a server on the connection's port.** The identity a handshake
uses (`pickIdentityBy`) is `certServer`'s (the SNI name's server, or the port's default) when that
server has one; otherwise the first server on the port that has one. Either way it is the
identity of a server that listens on the port. When the fallback is taken, the certificate sent is
not `certServer`'s, but the request is still answered as `misdirected` decides from `certServer`
(R38). -/
theorem pickIdentityBy_spec {α : Type} (ident : Server → Option α) (servers : List Server)
    (port : Nat) (sni : Option Bytes) :
    (∀ sv i, certServer servers port sni = some sv → ident sv = some i →
      pickIdentityBy ident servers port sni = some i) ∧
    ((certServer servers port sni).bind ident = none →
      pickIdentityBy ident servers port sni = (serversOn servers port).findSome? ident) ∧
    (∀ i, pickIdentityBy ident servers port sni = some i →
      ∃ sv ∈ serversOn servers port, ident sv = some i) := by
  refine ⟨fun sv i hc hi => by simp [pickIdentityBy, hc, hi], fun hn => by
    simp only [pickIdentityBy, hn], fun i hp => ?_⟩
  unfold pickIdentityBy at hp
  cases hc : certServer servers port sni with
  | none =>
    rw [hc] at hp
    simp only [Option.bind_none] at hp
    exact List.exists_of_findSome?_eq_some hp
  | some sv =>
    rw [hc] at hp
    simp only [Option.bind_some] at hp
    cases hi : ident sv with
    | some j =>
      rw [hi] at hp
      cases hp
      have hm := selectServer_port servers port _ sv hc
      exact ⟨sv, List.mem_filter.mpr ⟨hm.1, hm.2⟩, hi⟩
    | none =>
      rw [hi] at hp
      exact List.exists_of_findSome?_eq_some hp

end LeanNginx.Spec
