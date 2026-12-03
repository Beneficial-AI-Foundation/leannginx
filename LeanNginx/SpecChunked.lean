import LeanNginx.Spec
import LeanNginx.SpecServe
import LeanNginx.Proofs.Core
import LeanNginx.Serve
import LeanNginx.Proxy
import LeanNginx.Proofs.Chunked
import LeanNginx.Proofs.Frame
import LeanNginx.Proofs.FrameAgree
/-!
# Specification of chunked request bodies (RFC 9112 §6.1, §6.3, §7.1)

`Transfer-Encoding: chunked` on requests (`bodyFraming`, `LeanNginx/Chunked.lean`), stated for
all inputs: which requests may be chunked, the strict decoder (sound and complete for the
grammar, so where a chunked body ends is unambiguous), the body limit, reading in pieces, framing
of the head, and what the proxy sends upstream. Same rules as `Spec.lean`: every theorem has a
docstring, vectors are kernel-checked, `./audit.sh` checks the axioms.
(nginx-tests: `http_chunked.t`, `body_chunked.t`, `proxy_chunked.t`.)
-/

set_option linter.unusedSimpArgs false

namespace LeanNginx.Spec
open LeanNginx LeanNginx.Proofs

/-! ## 1. Which requests are chunked -/

/-- **A chunked request says so exactly once, and only on HTTP/1.1.** An accepted request with
`chunked` set is HTTP/1.1, lists exactly the coding `chunked` (one or more `Transfer-Encoding`
fields, empty list elements aside), carries no `Content-Length`, and so has `contentLength` 0. -/
theorem parseRequest_chunked (head : Bytes) (r : Request) (h : parseRequest head = .ok r)
    (hc : r.chunked = true) :
    r.minor = 1 ∧ headerVals r.headers b!"content-length" = [] ∧
      teCodings r.headers = [b!"chunked"] ∧ r.contentLength = 0 := by
  have hok := parseRequest_ok head r h
  obtain ⟨hm, hcl, hte⟩ := (bodyFraming_ok _ _ _ hok.2.2.2.1).2 hc
  exact ⟨by have := hok.2.1; omega, hcl, hte, parseContentLength_none _ _ hok.2.2.2.2.1 hcl⟩

/-- **Every `Transfer-Encoding` request that is not exactly HTTP/1.1 + `chunked` alone is
refused, and the refusal closes the connection.** `bodyFraming` answers 400 for HTTP/1.0
(RFC 9112 §6.1), for `Content-Length` with it, for chunked not last or applied twice (RFC 9112
§6.3), and 501 for any other coding before chunked; both statuses are in `closesStream`. -/
theorem bodyFraming_refusals (minor : Nat) (hs : List (Bytes × Bytes)) :
    (headerVals hs b!"transfer-encoding" ≠ [] → minor = 0 → bodyFraming minor hs = .error 400) ∧
    (headerVals hs b!"transfer-encoding" ≠ [] → headerVals hs b!"content-length" ≠ [] →
      bodyFraming minor hs = .error 400) ∧
    (headerVals hs b!"transfer-encoding" ≠ [] → (teCodings hs).getLast? ≠ some b!"chunked" →
      bodyFraming minor hs = .error 400) ∧
    (∀ e, bodyFraming minor hs = .error e → (e = 400 ∨ e = 501) ∧ e ∈ closesStream) := by
  refine ⟨fun hte hm => ?_, fun hte hcl => ?_, fun hte hlast => ?_, fun e he => ?_⟩
  · have : (headerVals hs b!"transfer-encoding").isEmpty = false := by simpa using hte
    simp [bodyFraming, this, hm]
  · have h1 : (headerVals hs b!"transfer-encoding").isEmpty = false := by simpa using hte
    have h2 : (headerVals hs b!"content-length").isEmpty = false := by simpa using hcl
    unfold bodyFraming
    rw [h1]
    by_cases hm : minor = 0 <;> simp [hm, h2]
  · have h1 : (headerVals hs b!"transfer-encoding").isEmpty = false := by simpa using hte
    have hne : (teCodings hs == [b!"chunked"]) = false := by
      rw [beq_eq_false_iff_ne]
      intro he
      rw [he] at hlast
      exact hlast rfl
    have hl : ((teCodings hs).getLast? == some b!"chunked") = false := by
      rw [beq_eq_false_iff_ne]; exact hlast
    unfold bodyFraming
    rw [h1]
    simp only [hne, hl, Bool.false_and, Bool.false_eq_true, if_false, ite_self]
  · unfold bodyFraming at he
    split at he
    · cases he
    · split at he
      · cases he; decide
      · split at he
        · cases he; decide
        · dsimp only at he
          split at he
          · cases he
          · split at he <;> (cases he; decide)

/-- Request-framing vectors: chunked alone is accepted on HTTP/1.1 (also split over two fields
and with empty list elements); on HTTP/1.0, with `Content-Length`, not last, or twice it is 400;
`gzip, chunked` is 501 (nginx: "unknown transfer-encoding"). -/
theorem vector_te_requests :
    ((parseRequest b!"POST / HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: chunked").toOption.map
      (·.chunked)) = some true ∧
    ((parseRequest b!"POST / HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: ,\r\nTransfer-Encoding: Chunked ").toOption.map
      (·.chunked)) = some true ∧
    parseRequest b!"POST / HTTP/1.0\r\nTransfer-Encoding: chunked" = .error 400 ∧
    parseRequest b!"POST / HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: chunked\r\nContent-Length: 0" = .error 400 ∧
    parseRequest b!"POST / HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: chunked, gzip" = .error 400 ∧
    parseRequest b!"POST / HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: chunked, chunked" = .error 400 ∧
    parseRequest b!"POST / HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: gzip" = .error 400 ∧
    parseRequest b!"POST / HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: gzip, chunked" = .error 501 := by
  decide +kernel

/-! ## 2. The decoder: sound, complete, and it never reads past the end -/

/-- `chunkFeed` in terms of the structural model `chunkGo` of the decoder's loop (the
tail-recursive `ChunkSt.run` computes the same state, data and count). -/
theorem chunkFeed_go (limit : Nat) (st : ChunkSt) (total : Nat) (piece : Bytes) :
    chunkFeed limit st total piece =
      (chunkVerdict limit (total + (chunkGo st piece).2.1.length) (chunkGo st piece).1
        (chunkGo st piece).2.2, (chunkGo st piece).2.1) := by
  simp only [chunkFeed, feed_eq_go]

/-- **Complete: every well-formed chunked body is read exactly.** For any chunks (sizes of 1–16
hex digits equal to their data's length, extensions per the grammar), any last chunk, any
well-formed trailer fields, and whatever follows: if the decoded data fits the limit, the body
ends exactly after the encoding's final CRLF and decodes to the chunks' data, extensions and
trailer ignored; if it does not fit, the answer is 413. -/
theorem chunkFeed_complete (limit : Nat) (cs : List Chunk) (zs x : Bytes)
    (tr : List (Bytes × Bytes)) (h : chunkedOk cs zs x tr = true) (rest : Bytes) :
    chunkFeed limit .start 0 (chunkedWire cs zs x tr ++ rest) =
      (if (cs.flatMap Chunk.data).length ≤ limit then .done (chunkedWire cs zs x tr).length
       else .tooBig, cs.flatMap Chunk.data) := by
  rw [chunkFeed_go, go_chunked cs zs x tr h rest]
  simp only [chunkVerdict, ChunkSt.pending, Nat.zero_add, Nat.add_zero]
  by_cases hl : (cs.flatMap Chunk.data).length ≤ limit
  · rw [if_pos hl, if_neg (Nat.not_lt.mpr hl)]
  · rw [if_neg hl, if_pos (Nat.lt_of_not_le hl)]

/-- **Sound: the decoder accepts only well-formed chunked bodies.** If reading a chunked body
from the start ends `used` bytes in, those bytes are exactly the encoding of well-formed chunks,
a last chunk and well-formed trailer fields (every line ending in CR LF, sizes of 1–16 hex
digits matching their data, extensions and trailer fields per the grammar); the body is those
chunks' data, within the limit. -/
theorem chunkFeed_sound (limit : Nat) (l body : Bytes) (used : Nat)
    (h : chunkFeed limit .start 0 l = (.done used, body)) :
    used ≤ l.length ∧ body.length ≤ limit ∧
      ∃ cs zs x tr, chunkedOk cs zs x tr = true ∧ l.take used = chunkedWire cs zs x tr ∧
        body = cs.flatMap Chunk.data := by
  rw [chunkFeed_go] at h
  simp only [Prod.mk.injEq] at h
  obtain ⟨hv, rfl⟩ := h
  unfold chunkVerdict at hv
  split at hv
  · cases hv
  · rename_i hlim
    split at hv
    · rename_i hdone
      cases hv
      have hg : chunkGo .start l = (.done, (chunkGo .start l).2.1, (chunkGo .start l).2.2) := by
        rw [← hdone]
      refine ⟨?_, ?_, go_done_sound l _ _ hg⟩
      · rcases go_len l .start with h1 | h1 <;> omega
      · rw [hdone] at hlim; simp [ChunkSt.pending] at hlim; omega
    · cases hv
    · cases hv

/-- **Nothing after the end is looked at.** If a chunked body ends `used` bytes in, replacing
everything after those bytes (the next request, or garbage) gives the same verdict and data. -/
theorem chunkFeed_no_lookahead (limit : Nat) (st : ChunkSt) (total : Nat) (l body : Bytes)
    (used : Nat) (h : chunkFeed limit st total l = (.done used, body)) (r : Bytes) :
    chunkFeed limit st total (l.take used ++ r) = (.done used, body) := by
  rw [chunkFeed_go] at h ⊢
  have hst : (chunkGo st l).1.stopped = true := by
    simp only [Prod.mk.injEq] at h
    unfold chunkVerdict at h
    split at h
    · simp at h
    · split at h
      · rename_i hd; rw [hd]; rfl
      · simp at h
      · simp at h
  have hu : (chunkGo st l).2.2 = used := by
    simp only [Prod.mk.injEq] at h
    unfold chunkVerdict at h
    split at h
    · simp at h
    · split at h
      · simp at h; omega
      · simp at h
      · simp at h
  have ht := go_take l st hst r
  rw [hu] at ht
  rw [ht]
  exact h

/-- **The end of a chunked body is unambiguous.** Two well-formed encodings that start the same
stream are the same encoding with the same data: no proper prefix of a well-formed chunked body
is itself one, so every parser of the grammar finds the end where this one does (CWE-444). -/
theorem chunked_unique (cs₁ : List Chunk) (zs₁ x₁ : Bytes) (tr₁ : List (Bytes × Bytes))
    (cs₂ : List Chunk) (zs₂ x₂ : Bytes) (tr₂ : List (Bytes × Bytes)) (r₁ r₂ : Bytes)
    (h₁ : chunkedOk cs₁ zs₁ x₁ tr₁ = true) (h₂ : chunkedOk cs₂ zs₂ x₂ tr₂ = true)
    (he : chunkedWire cs₁ zs₁ x₁ tr₁ ++ r₁ = chunkedWire cs₂ zs₂ x₂ tr₂ ++ r₂) :
    chunkedWire cs₁ zs₁ x₁ tr₁ = chunkedWire cs₂ zs₂ x₂ tr₂ ∧
      cs₁.flatMap Chunk.data = cs₂.flatMap Chunk.data := by
  have g1 := go_chunked cs₁ zs₁ x₁ tr₁ h₁ r₁
  have g2 := go_chunked cs₂ zs₂ x₂ tr₂ h₂ r₂
  rw [he, g2] at g1
  simp only [Prod.mk.injEq] at g1
  obtain ⟨_, hd, hl⟩ := g1
  refine ⟨?_, hd.symm⟩
  have t1 := congrArg (List.take (chunkedWire cs₁ zs₁ x₁ tr₁).length) he
  have a1 : (chunkedWire cs₁ zs₁ x₁ tr₁ ++ r₁).take (chunkedWire cs₁ zs₁ x₁ tr₁).length =
      chunkedWire cs₁ zs₁ x₁ tr₁ := by simp
  have a2 : (chunkedWire cs₂ zs₂ x₂ tr₂ ++ r₂).take (chunkedWire cs₁ zs₁ x₁ tr₁).length =
      chunkedWire cs₂ zs₂ x₂ tr₂ := by rw [← hl]; simp
  rw [a1, a2] at t1
  exact t1

/-- **Malformed framing is refused for any continuation.** A stream that the decoder finds
malformed is malformed whatever follows: the verdict `bad` is final (400 and close). -/
theorem chunkFeed_bad_final (limit : Nat) (st : ChunkSt) (total : Nat) (l : Bytes)
    (h : (chunkFeed limit st total l).1 = .bad) (r : Bytes) :
    (chunkFeed limit st total (l ++ r)).1 = .bad := by
  rw [chunkFeed_go] at h ⊢
  have herr : (chunkGo st l).1 = .err := by
    unfold chunkVerdict at h
    split at h
    · cases h
    · split at h
      · cases h
      · assumption
      · cases h
  rw [go_append_stopped l r st (by rw [herr]; rfl)]
  simp only at h ⊢
  exact h

/-! ## 3. The body limit and reading in pieces -/

/-- **The body limit holds at every point** (`client_max_body_size`, 413). While more is needed,
the bytes decoded so far plus the declared size of the chunk being read are within the limit;
a finished body is within the limit; reading continues from exactly the decoded count. -/
theorem chunkFeed_limit (limit : Nat) (st : ChunkSt) (total : Nat) (l : Bytes) :
    (∀ st' t' out, chunkFeed limit st total l = (.more st' t', out) →
      t' = total + out.length ∧ t' + st'.pending ≤ limit) ∧
    (∀ used out, chunkFeed limit st total l = (.done used, out) → total + out.length ≤ limit) := by
  rw [chunkFeed_go]
  refine ⟨fun st' t' out h => ?_, fun used out h => ?_⟩
  · simp only [Prod.mk.injEq] at h
    obtain ⟨hv, rfl⟩ := h
    unfold chunkVerdict at hv
    split at hv
    · cases hv
    · rename_i hlim
      split at hv
      · cases hv
      · cases hv
      · cases hv; exact ⟨rfl, by omega⟩
  · simp only [Prod.mk.injEq] at h
    obtain ⟨hv, rfl⟩ := h
    unfold chunkVerdict at hv
    split at hv
    · cases hv
    · rename_i hlim
      split at hv
      · rename_i hd; rw [hd] at hlim; simp [ChunkSt.pending] at hlim; omega
      · cases hv
      · cases hv

/-- **Reading piece by piece is reading the whole stream.** The shell feeds `chunkFeed` each
piece it receives while the verdict is `more`. Feeding `a` and then `b` gives the verdict and the
data that feeding `a ++ b` at once gives (an end found in `b` lies `a.length` bytes further into
`a ++ b`), so all the theorems above, stated for the whole stream, hold for what the shell does. -/
theorem chunkFeed_append (limit : Nat) (st : ChunkSt) (total : Nat) (a b : Bytes)
    (st' : ChunkSt) (t' : Nat) (o₁ : Bytes) (h : chunkFeed limit st total a = (.more st' t', o₁)) :
    chunkFeed limit st total (a ++ b) =
      ((chunkFeed limit st' t' b).1.after a.length, o₁ ++ (chunkFeed limit st' t' b).2) := by
  rw [chunkFeed_go] at h
  simp only [Prod.mk.injEq] at h
  obtain ⟨hv, rfl⟩ := h
  have hmore : (chunkGo st a).1 = st' ∧ t' = total + (chunkGo st a).2.1.length ∧
      st'.stopped = false := by
    unfold chunkVerdict at hv
    split at hv
    · cases hv
    · split at hv
      · cases hv
      · cases hv
      · rename_i s hd herr
        cases hv
        refine ⟨rfl, rfl, ?_⟩
        cases s <;> simp_all [ChunkSt.stopped]
  obtain ⟨hs1, ht, hns⟩ := hmore
  have hlen : (chunkGo st a).2.2 = a.length := by
    rcases go_len a st with h1 | h1
    · exact h1
    · rw [hs1] at h1; rw [hns] at h1; simp at h1
  rw [chunkFeed_go, chunkFeed_go, go_append_full a b st hlen, hs1, ht]
  simp only [List.length_append, Nat.add_assoc]
  unfold chunkVerdict
  split
  · rfl
  · split <;> rfl

/-- Decoder vectors: a body with an extension and a trailer field, followed by the next request
(the end is found exactly before it, the trailer is not decoded); a body split across pieces;
and refusals: a bare LF after a size or after data, a CR without LF, a 17-digit size, an
extension that is not `;name`, a size with a sign, a trailer line without a colon, and a body
over the limit (413, decided from the declared size before its data arrives). -/
theorem vector_chunked :
    chunkFeed 100 .start 0 b!"5;a=\"b\"\r\nhello\r\n1\r\n!\r\n0\r\nX-T: v\r\n\r\nGET / " =
      (.done 35, b!"hello!") ∧
    (chunkFeed 100 .start 0 b!"5\r\nhel").1 = .more (.data 2) 3 ∧
    chunkFeed 100 .start 0 b!"5\nhello\r\n0\r\n\r\n" = (.bad, []) ∧
    (chunkFeed 100 .start 0 b!"5\r\nhello\n0\r\n\r\n").1 = .bad ∧
    (chunkFeed 100 .start 0 b!"5\r\nhello\r\n0\r\n\n").1 = .bad ∧
    (chunkFeed 100 .start 0 b!"5\rhello\r\n0\r\n\r\n").1 = .bad ∧
    (chunkFeed 100 .start 0 b!"00000000000000001\r\nx\r\n0\r\n\r\n").1 = .bad ∧
    (chunkFeed 100 .start 0 b!"5 x\r\nhello\r\n0\r\n\r\n").1 = .bad ∧
    (chunkFeed 100 .start 0 b!"+5\r\nhello\r\n0\r\n\r\n").1 = .bad ∧
    (chunkFeed 100 .start 0 b!"0\r\nX-T\r\n\r\n").1 = .bad ∧
    (chunkFeed 3 .start 0 b!"5\r\n").1 = .tooBig := by
  decide +kernel

/-! ## 4. Framing: the head of a chunked request -/

/-- **A chunked request's head is framed as any other, and the request comes from it alone.**
When `frame` hands over a chunked body, the buffer is: empty-line bytes, the head, the empty line
that ends it (no earlier one), and then the chunked body from `bodyStart`. The request is what
the head parses to (R1): its fields are the head's lines, so no trailer field (which comes after
`bodyStart`, inside the chunked body) is ever among them. -/
theorem frame_chunked (buf : ByteArray) (k mb : Nat) (req : Request) (hs he bs : Nat)
    (h : frame buf k mb = .chunked req hs he bs) :
    let l := buf.data.toList
    l = l.take hs ++ l.extract hs he ++ l.extract he bs ++ l.drop bs ∧
    (∀ c ∈ l.take hs, c = 10 ∨ c = 13) ∧
    (l.extract he bs = [10, 10] ∨ l.extract he bs = [10, 13, 10]) ∧
    parseRequest (l.extract hs he) = .ok req ∧ req.chunked = true ∧ bs ≤ buf.size ∧
    ∀ j, max hs k ≤ j → j < he → headEndAt buf j = none := by
  intro l
  unfold frame at h; dsimp only at h
  split at h
  · split at h <;> simp at h
  · rename_i he' bs' hfind
    obtain ⟨h1, h2, h3, h4⟩ := findHeadEndFrom_first buf _ _ rfl he' bs' hfind
    have hb := headEndAt_bound buf he' bs' h3
    have hsk := skipNL_spec buf 0
    split at h
    · simp at h
    · split at h
      · simp at h
      · rename_i req' hp
        split at h
        · rename_i hc
          simp only [Frame.chunked.injEq] at h
          obtain ⟨rfl, rfl, rfl, rfl⟩ := h
          have hsize : buf.size = l.length := size_eq buf
          have hs1 : skipNL buf 0 ≤ he' := by omega
          have hsplit := list_split5 l (skipNL buf 0) he' bs' bs' hs1 (Nat.le_of_lt hb.1)
            (Nat.le_refl _)
          have hnil : l.extract bs' bs' = [] := by simp [List.extract_eq_take_drop]
          rw [hnil, List.append_nil] at hsplit
          refine ⟨hsplit, take_all_nl buf _ (fun j hj => hsk.2.2 j (Nat.zero_le _) hj),
            headEndAt_sep buf _ _ h3, ?_, hc, hb.2, h4⟩
          rw [← hp, ByteArray.data_extract, Array.toList_extract]
        · split at h
          · simp at h
          · split at h <;> simp at h

/-- **The request of a chunked body does not depend on the body.** If `frame` hands over a
chunked body at `bodyStart`, then any buffer that starts with the same `bodyStart` bytes, followed
by anything at all (other chunks, other extensions, any trailer section, other requests), is
framed to the same request with the same positions. In particular no trailer field can change
the request's fields, its host, its target or its framing. -/
theorem frame_chunked_prefix (buf : ByteArray) (k mb : Nat) (req : Request) (hs he bs : Nat)
    (h : frame buf k mb = .chunked req hs he bs) (d : ByteArray) :
    frame (buf.extract 0 bs ++ d) k mb = .chunked req hs he bs := by
  have hbs := (frame_chunked buf k mb req hs he bs h).2.2.2.2.2.1
  have hag := agree_prefix buf d bs hbs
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
        · rename_i hc
          simp only [Frame.chunked.injEq] at h
          obtain ⟨rfl, rfl, rfl, rfl⟩ := h
          have hfirst := findHeadEndFrom_first buf _ _ rfl he' bs' hfind
          have hr := headEndAt_range buf he' bs' hfirst.2.2.1
          have hsk : skipNL (buf.extract 0 bs' ++ d) 0 = skipNL buf 0 :=
            skipNL_agree buf _ bs' hag 0 (by omega)
          have hfind' := findHeadEndFrom_agree buf _ bs' hag _ _ rfl he' bs' hfind (Nat.le_refl _)
          have hex := extract_agree buf _ bs' (skipNL buf 0) he' hag (by omega)
          unfold frame
          dsimp only
          rw [hsk, hfind']
          dsimp only
          rw [← hex, if_neg hmax, hp]
          simp [hc]
        · split at h
          · simp at h
          · split at h <;> simp at h

/-! ## 5. The proxy and chunked bodies -/

/-- **The upstream never sees `Transfer-Encoding`, and sees the decoded length.** Whatever fields
the client sent (a chunked request's `Transfer-Encoding` included), the request to the upstream
has no `Transfer-Encoding` field, and exactly one `Content-Length`, equal to the length of the
body forwarded (for a chunked request, the decoded body), when there is a body or the method is
POST/PUT/PATCH (R31). -/
theorem upstreamFields_no_te (host m : Bytes) (hs : List (Bytes × Bytes)) (n : Nat) :
    (upstreamFields host m hs n).filter (fun f => wireName f.1 == b!"transfer-encoding") = [] ∧
    (upstreamFields host m hs n).filter (fun f => wireName f.1 == b!"content-length") =
      if n > 0 || needsLength m then [(b!"Content-Length", decDigits n)] else [] := by
  refine ⟨?_, Spec.upstreamFields_cl host m hs n⟩
  have hf : (forwardable hs).filter (fun f => wireName f.1 == b!"transfer-encoding") = [] := by
    rw [List.filter_eq_nil_iff]
    intro f hf heq
    have := (Spec.forwardable_spec hs f hf).2.1
    simp only [beq_iff_eq] at heq
    rw [heq] at this
    exact this (by decide)
  simp only [upstreamFields, List.filter_append, hf, List.append_nil]
  have hH : wireName b!"Host" = b!"host" := by decide
  have hC : wireName b!"Connection" = b!"connection" := by decide
  have hL : wireName b!"Content-Length" = b!"content-length" := by decide
  split <;> simp [List.filter_cons, hH, hC, hL]

/-- **An HTTP/1.0 upstream response with `Transfer-Encoding` is refused (502).** RFC 9112 §6.1:
such a message's framing is faulty. The proxy answers 502 and relays nothing of it (nginx does
the same), instead of decoding it as chunked. -/
theorem upstreamVerdict_http10_te (head : Bytes) (code : Nat) (hs : List (Bytes × Bytes))
    (h10 : isPrefixB b!"HTTP/1.0" head = true) (hp : parseUpstreamHead head = some (code, hs))
    (hc : 200 ≤ code) (hte : headerVals hs b!"transfer-encoding" ≠ []) :
    upstreamVerdict head = .bad := by
  have hte' : (headerVals hs b!"transfer-encoding").isEmpty = false := by simpa using hte
  simp [upstreamVerdict, hp, Nat.not_lt.mpr hc, h10, hte']

end LeanNginx.Spec
