import LeanNginx.Chunked
/-! Lemmas about the strict chunked decoder (`LeanNginx/Chunked.lean`). -/

set_option linter.unusedSimpArgs false

namespace LeanNginx.Proofs
open LeanNginx

/-! ## A structural model of `ChunkSt.run` -/

/-- `ChunkSt.run` without the accumulator: state, data bytes, bytes consumed. -/
def chunkGo : ChunkSt → Bytes → ChunkSt × Bytes × Nat
  | s, [] => (s, [], 0)
  | s, c :: cs =>
    if s.stopped then (s, [], 0)
    else
      let r := chunkGo (s.step c).1 cs
      (r.1, (s.step c).2.toList ++ r.2.1, r.2.2 + 1)

theorem run_eq_go : ∀ (bs : Bytes) (s : ChunkSt) (out : Bytes) (n : Nat),
    s.run bs out n = ((chunkGo s bs).1, out.reverse ++ (chunkGo s bs).2.1, n + (chunkGo s bs).2.2)
  | [], s, out, n => by simp [ChunkSt.run, chunkGo]
  | c :: cs, s, out, n => by
    by_cases hs : s.stopped = true
    · simp [ChunkSt.run, chunkGo, hs]
    · have hs' : s.stopped = false := by simpa using hs
      rcases hst : s.step c with ⟨s', _ | b⟩
      · simp only [ChunkSt.run, hs', chunkGo, hst, Bool.false_eq_true, if_false]
        rw [run_eq_go cs s' out (n + 1)]
        simp [Nat.add_assoc, Nat.add_comm 1]
      · simp only [ChunkSt.run, hs', chunkGo, hst, Bool.false_eq_true, if_false]
        rw [run_eq_go cs s' (b :: out) (n + 1)]
        simp [Nat.add_assoc, Nat.add_comm 1]

theorem feed_eq_go (s : ChunkSt) (bs : Bytes) : s.feed bs = chunkGo s bs := by
  simp [ChunkSt.feed, run_eq_go]

theorem go_stopped (s : ChunkSt) (h : s.stopped = true) : ∀ bs, chunkGo s bs = (s, [], 0)
  | [] => rfl
  | _ :: _ => by simp [chunkGo, h]

theorem go_len : ∀ (bs : Bytes) (s : ChunkSt),
    (chunkGo s bs).2.2 = bs.length ∨ ((chunkGo s bs).1.stopped = true ∧ (chunkGo s bs).2.2 < bs.length)
  | [], s => by simp [chunkGo]
  | c :: cs, s => by
    by_cases hs : s.stopped = true
    · right; simp [chunkGo, hs]
    · simp only [chunkGo, hs, Bool.false_eq_true, if_false, List.length_cons]
      rcases go_len cs (s.step c).1 with h | h
      · left; omega
      · right; exact ⟨h.1, by omega⟩

theorem go_append_full : ∀ (a b : Bytes) (s : ChunkSt), (chunkGo s a).2.2 = a.length →
    chunkGo s (a ++ b) =
      ((chunkGo (chunkGo s a).1 b).1, (chunkGo s a).2.1 ++ (chunkGo (chunkGo s a).1 b).2.1,
        a.length + (chunkGo (chunkGo s a).1 b).2.2)
  | [], b, s, _ => by simp [chunkGo]
  | c :: a, b, s, h => by
    by_cases hs : s.stopped = true
    · simp [chunkGo, hs] at h
    · simp only [chunkGo, hs, Bool.false_eq_true, if_false, List.length_cons,
        Nat.add_right_cancel_iff] at h ⊢
      rw [List.cons_append]
      simp only [chunkGo, hs, Bool.false_eq_true, if_false]
      rw [go_append_full a b _ h]
      simp [List.append_assoc]
      omega

theorem go_append_stopped : ∀ (a b : Bytes) (s : ChunkSt), (chunkGo s a).1.stopped = true →
    chunkGo s (a ++ b) = chunkGo s a
  | [], b, s, h => by simp [chunkGo] at h ⊢; exact go_stopped s h b
  | c :: a, b, s, h => by
    by_cases hs : s.stopped = true
    · simp [chunkGo, hs]
    · simp only [chunkGo, hs, Bool.false_eq_true, if_false] at h ⊢
      rw [List.cons_append]
      simp only [chunkGo, hs, Bool.false_eq_true, if_false]
      rw [go_append_stopped a b _ h]

/-- Bytes after the stop are never looked at. -/
theorem go_take (bs : Bytes) (s : ChunkSt) (h : (chunkGo s bs).1.stopped = true) (r : Bytes) :
    chunkGo s (bs.take (chunkGo s bs).2.2 ++ r) = chunkGo s bs := by
  have key : ∀ (bs : Bytes) (s : ChunkSt), (chunkGo s bs).1.stopped = true →
      ∀ r, chunkGo s (bs.take (chunkGo s bs).2.2 ++ r) = chunkGo s bs := by
    intro bs
    induction bs with
    | nil => intro s h r; simp [chunkGo] at h ⊢; exact go_stopped s h r
    | cons c cs ih =>
      intro s h r
      by_cases hs : s.stopped = true
      · simp [chunkGo, hs]; exact go_stopped s hs _
      · simp only [chunkGo, hs, Bool.false_eq_true, if_false] at h ⊢
        rw [List.take_succ_cons, List.cons_append]
        simp only [chunkGo, hs, Bool.false_eq_true, if_false]
        rw [ih _ h r]
  exact key bs s h r

/-! ## Segments: a byte string read from one state to another, consumed whole -/

/-- `x` takes the decoder from `s` to `s'`, decoding `o`, without stopping before its end. -/
def Seg (s : ChunkSt) (x : Bytes) (s' : ChunkSt) (o : Bytes) : Prop := chunkGo s x = (s', o, x.length)

theorem seg_nil (s : ChunkSt) : Seg s [] s [] := rfl

theorem seg_append {s s1 s2 : ChunkSt} {x y o1 o2 : Bytes} (h1 : Seg s x s1 o1) (h2 : Seg s1 y s2 o2) :
    Seg s (x ++ y) s2 (o1 ++ o2) := by
  unfold Seg at *
  rw [go_append_full x y s (by rw [h1]), h1]
  simp only [h2, List.length_append]

theorem seg_cons {s s1 s2 : ChunkSt} {c : UInt8} {x o : Bytes} (hs : s.stopped = false)
    (hst : s.step c = (s1, none)) (h : Seg s1 x s2 o) : Seg s (c :: x) s2 o := by
  unfold Seg at *
  simp [chunkGo, hs, hst, h]

theorem seg_cons_out {s s1 s2 : ChunkSt} {c b : UInt8} {x o : Bytes} (hs : s.stopped = false)
    (hst : s.step c = (s1, some b)) (h : Seg s1 x s2 o) : Seg s (c :: x) s2 (b :: o) := by
  unfold Seg at *
  simp [chunkGo, hs, hst, h]

theorem seg_one {s s1 : ChunkSt} {c : UInt8} (hs : s.stopped = false) (hst : s.step c = (s1, none)) :
    Seg s [c] s1 [] := seg_cons hs hst (seg_nil s1)

/-! ## Facts about single bytes -/

theorem extStep_cr (e : ExtSt) : extStep e 13 = none := by cases e <;> decide

theorem extStep_ws_nat : ∀ n, n < 256 → ∀ e, extStep .ws n.toUInt8 = some e →
    hexVal? n.toUInt8 = none ∧ n.toUInt8 ≠ 13 := by
  decide +kernel

theorem extStep_ws_byte (c : UInt8) (e : ExtSt) (h : extStep .ws c = some e) :
    hexVal? c = none ∧ c ≠ 13 := by
  have := extStep_ws_nat c.toNat c.toNat_lt e
  rw [show c.toNat.toUInt8 = c by simp] at this
  exact this h

theorem tchar_not_colon : isTChar 58 = false := by decide

theorem tchar_ne_cr_nat : ∀ n, n < 256 → isTChar n.toUInt8 = true → n.toUInt8 ≠ 13 ∧ n.toUInt8 ≠ 58 := by
  decide +kernel

theorem tchar_ne (c : UInt8) (h : isTChar c = true) : c ≠ 13 ∧ c ≠ 58 := by
  have := tchar_ne_cr_nat c.toNat c.toNat_lt
  rw [show c.toNat.toUInt8 = c by simp] at this
  exact this h

theorem fieldByte_ne_cr (c : UInt8) (h : fieldByteOk c = true) : c ≠ 13 := by
  intro e; subst e; revert h; decide

theorem extRun_append : ∀ (a b : Bytes) (e : ExtSt),
    extRun e (a ++ b) = (extRun e a).bind (fun e' => extRun e' b)
  | [], b, e => by simp [extRun]
  | c :: a, b, e => by
    simp only [List.cons_append, extRun]
    cases extStep e c with
    | none => rfl
    | some e' => exact extRun_append a b e'

theorem extRun_no_cr : ∀ (x : Bytes) (e e' : ExtSt), extRun e x = some e' → ∀ c ∈ x, c ≠ 13
  | [], _, _, _ => by simp
  | c :: x, e, e', h => by
    simp only [extRun] at h
    cases hs : extStep e c with
    | none => rw [hs] at h; cases h
    | some e1 =>
      rw [hs] at h
      intro d hd
      cases List.mem_cons.mp hd with
      | inl hd => subst hd; intro h13; subst h13; rw [extStep_cr] at hs; cases hs
      | inr hd => exact extRun_no_cr x e1 e' h d hd

/-! ## Completeness: every well-formed encoding is read whole -/

theorem seg_digits : ∀ (ds : Bytes) (acc n : Nat), (∀ c ∈ ds, (hexVal? c).isSome = true) →
    n + ds.length ≤ maxSizeDigits →
    Seg (.size acc n) ds (.size (ds.foldl (fun a c => a * 16 + (hexVal? c).getD 0) acc)
      (n + ds.length)) []
  | [], acc, n, _, _ => by simpa using seg_nil (.size acc n)
  | c :: ds, acc, n, hh, hl => by
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hh c (by simp))
    have hn : n < maxSizeDigits := by simp at hl; omega
    have hst : (ChunkSt.size acc n).step c = (.size (acc * 16 + v) (n + 1), none) := by
      simp [ChunkSt.step, hv, hn]
    have := seg_digits ds (acc * 16 + v) (n + 1) (fun d hd => hh d (by simp [hd]))
      (by simp at hl; omega)
    have e : n + 1 + ds.length = n + (c :: ds).length := by simp; omega
    rw [e] at this
    simpa [List.foldl, hv] using seg_cons rfl hst this

theorem seg_ext_tail (acc : Nat) : ∀ (x : Bytes) (e e' : ExtSt) (len : Nat), extRun e x = some e' →
    len + x.length ≤ maxExt → Seg (.ext acc e len) x (.ext acc e' (len + x.length)) []
  | [], e, e', len, h, _ => by simp [extRun] at h; subst h; simpa using seg_nil _
  | c :: x, e, e', len, h, hl => by
    simp only [extRun] at h
    cases hs : extStep e c with
    | none => rw [hs] at h; cases h
    | some e1 =>
      rw [hs] at h
      have hc : c ≠ 13 := by intro h13; subst h13; rw [extStep_cr] at hs; cases hs
      have hlt : len < maxExt := by simp at hl; omega
      have hst : (ChunkSt.ext acc e len).step c = (.ext acc e1 (len + 1), none) := by
        simp [ChunkSt.step, hc, hlt, hs]
      have := seg_ext_tail acc x e1 e' (len + 1) h (by simp at hl; omega)
      have e2 : len + 1 + x.length = len + (c :: x).length := by simp; omega
      rw [e2] at this
      exact seg_cons rfl hst this

/-- A size line: digits, extension, CRLF. -/
theorem seg_size_line (ds x : Bytes) (hd : sizeDigitsOk ds = true) (hx : extOk x = true) :
    Seg (.size 0 0) (ds ++ x ++ crlf) (ChunkSt.afterSize (hexValue ds)) [] := by
  simp only [sizeDigitsOk, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    decide_eq_true_eq, List.all_eq_true] at hd
  obtain ⟨⟨hne, hlen⟩, hhex⟩ := hd
  have h1 := seg_digits ds 0 0 hhex (by simpa using hlen)
  rw [Nat.zero_add] at h1
  have hn : ds.length ≠ 0 := by simpa using hne
  have hlf : (ChunkSt.sizeLF (hexValue ds)).step 10 = (ChunkSt.afterSize (hexValue ds), none) := by
    simp [ChunkSt.step]
  rcases x with _ | ⟨c, x'⟩
  · have hcr : (ChunkSt.size (hexValue ds) ds.length).step 13 = (.sizeLF (hexValue ds), none) := by
      simp [ChunkSt.step, hexVal?, isDigit, hn]
    have := seg_append h1 (seg_cons rfl hcr (seg_one rfl hlf))
    simpa [crlf, hexValue] using this
  · simp only [extOk, List.isEmpty_cons, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hx
    obtain ⟨hxl, hrun⟩ := hx
    simp only [extRun] at hrun
    cases hs : extStep .ws c with
    | none => simp [hs] at hrun
    | some e1 =>
      cases hr : extRun e1 x' with
      | none => simp [hs, hr] at hrun
      | some e =>
        simp only [hs, hr] at hrun
        obtain ⟨hhv, hc⟩ := extStep_ws_byte c e1 hs
        have hst : (ChunkSt.size (hexValue ds) ds.length).step c = (.ext (hexValue ds) e1 1, none) := by
          simp [ChunkSt.step, hhv, hn, hc, hs]
        have h2 := seg_ext_tail (hexValue ds) x' e1 e 1 hr (by simpa [Nat.add_comm] using hxl)
        have hcr : (ChunkSt.ext (hexValue ds) e (1 + x'.length)).step 13 = (.sizeLF (hexValue ds), none) := by
          simp [ChunkSt.step, hrun]
        have := seg_append h1 (seg_cons rfl hst (seg_append h2 (seg_cons rfl hcr (seg_one rfl hlf))))
        simpa [crlf, hexValue, List.append_assoc] using this

theorem seg_data : ∀ (d : Bytes), d ≠ [] → Seg (.data d.length) d .dataCR d
  | [], h => absurd rfl h
  | [c], _ => by
    have hst : (ChunkSt.data 1).step c = (.dataCR, some c) := by simp [ChunkSt.step]
    simpa using seg_cons_out rfl hst (seg_nil _)
  | c :: c' :: d, _ => by
    have hst : (ChunkSt.data (c' :: d).length.succ).step c = (.data (c' :: d).length, some c) := by
      simp [ChunkSt.step]
    have := seg_cons_out rfl hst (seg_data (c' :: d) (by simp))
    simpa using this

theorem seg_chunk (c : Chunk) (h : c.ok = true) : Seg (.size 0 0) c.wire (.size 0 0) c.data := by
  simp only [Chunk.ok, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', List.isEmpty_eq_false_iff] at h
  obtain ⟨⟨⟨hd, hv⟩, hne⟩, hx⟩ := h
  have h1 := seg_size_line c.size c.ext hd hx
  have ha : ChunkSt.afterSize (hexValue c.size) = .data c.data.length := by
    have : c.data.length ≠ 0 := by simpa using hne
    simp [ChunkSt.afterSize, hv, this]
  rw [ha] at h1
  have hcr : ChunkSt.dataCR.step 13 = (.dataLF, none) := rfl
  have hlf : ChunkSt.dataLF.step 10 = (.size 0 0, none) := rfl
  have := seg_append (seg_append h1 (seg_data c.data hne)) (seg_cons rfl hcr (seg_one rfl hlf))
  simpa [Chunk.wire, crlf, List.append_assoc] using this

theorem seg_chunks : ∀ (cs : List Chunk), (∀ c ∈ cs, c.ok = true) →
    Seg (.size 0 0) (cs.flatMap Chunk.wire) (.size 0 0) (cs.flatMap Chunk.data)
  | [], _ => seg_nil _
  | c :: cs, h => by
    simpa using seg_append (seg_chunk c (h c (by simp))) (seg_chunks cs (fun d hd => h d (by simp [hd])))

theorem seg_name : ∀ (nm : Bytes) (len : Nat), (∀ c ∈ nm, isTChar c = true) →
    len + nm.length ≤ maxTrailer → Seg (.tName len) nm (.tName (len + nm.length)) []
  | [], len, _, _ => by simpa using seg_nil _
  | c :: nm, len, ht, hl => by
    have htc := ht c (by simp)
    have hne := tchar_ne c htc
    have hlt : len < maxTrailer := by simp at hl; omega
    have hst : (ChunkSt.tName len).step c = (.tName (len + 1), none) := by
      simp [ChunkSt.step, htc, hlt, hne.2]
    have := seg_name nm (len + 1) (fun d hd => ht d (by simp [hd])) (by simp at hl; omega)
    have e : len + 1 + nm.length = len + (c :: nm).length := by simp; omega
    rw [e] at this
    exact seg_cons rfl hst this

theorem seg_value : ∀ (v : Bytes) (len : Nat), (∀ c ∈ v, fieldByteOk c = true) →
    len + v.length ≤ maxTrailer → Seg (.tValue len) v (.tValue (len + v.length)) []
  | [], len, _, _ => by simpa using seg_nil _
  | c :: v, len, hv, hl => by
    have hf := hv c (by simp)
    have hc := fieldByte_ne_cr c hf
    have hlt : len < maxTrailer := by simp at hl; omega
    have hst : (ChunkSt.tValue len).step c = (.tValue (len + 1), none) := by
      simp [ChunkSt.step, hf, hlt, hc]
    have := seg_value v (len + 1) (fun d hd => hv d (by simp [hd])) (by simp at hl; omega)
    have e : len + 1 + v.length = len + (c :: v).length := by simp; omega
    rw [e] at this
    exact seg_cons rfl hst this

theorem seg_trailer_line (f : Bytes × Bytes) (len : Nat) (hn : isToken f.1 = true)
    (hv : validValue f.2 = true) (hl : len + (f.1.length + 1 + f.2.length) ≤ maxTrailer) :
    Seg (.tLine len) (trailerWire f) (.tLine (len + (f.1.length + 1 + f.2.length))) [] := by
  obtain ⟨nm, v⟩ := f
  simp only [isToken, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    List.all_eq_true] at hn
  simp only [validValue, List.all_eq_true] at hv
  obtain ⟨hne, ht⟩ := hn
  rcases nm with _ | ⟨c, nm'⟩
  · exact absurd rfl hne
  · have htc := ht c (by simp)
    have hlt : len < maxTrailer := by simp at hl; omega
    have hst : (ChunkSt.tLine len).step c = (.tName (len + 1), none) := by
      simp [ChunkSt.step, htc, hlt, (tchar_ne c htc).1]
    have h2 := seg_name nm' (len + 1) (fun d hd => ht d (by simp [hd])) (by simp at hl; omega)
    have hlt2 : len + 1 + nm'.length < maxTrailer := by simp at hl; omega
    have hcol : (ChunkSt.tName (len + 1 + nm'.length)).step 58 =
        (.tValue (len + 1 + nm'.length + 1), none) := by
      simp [ChunkSt.step, hlt2]
    have h3 := seg_value v (len + 1 + nm'.length + 1) hv (by simp at hl; omega)
    have hcr : (ChunkSt.tValue (len + 1 + nm'.length + 1 + v.length)).step 13 =
        (.tLF (len + 1 + nm'.length + 1 + v.length), none) := by simp [ChunkSt.step]
    have hlf : (ChunkSt.tLF (len + 1 + nm'.length + 1 + v.length)).step 10 =
        (.tLine (len + 1 + nm'.length + 1 + v.length), none) := by simp [ChunkSt.step]
    have := seg_cons rfl hst (seg_append h2 (seg_cons rfl hcol (seg_append h3
      (seg_cons rfl hcr (seg_one rfl hlf)))))
    have e : len + 1 + nm'.length + 1 + v.length = len + ((c :: nm').length + 1 + v.length) := by
      simp; omega
    rw [e] at this
    simpa [trailerWire, crlf, List.append_assoc] using this

theorem seg_trailers : ∀ (tr : List (Bytes × Bytes)) (len : Nat),
    (∀ f ∈ tr, isToken f.1 = true ∧ validValue f.2 = true) → len + trailerLen tr ≤ maxTrailer →
    Seg (.tLine len) (tr.flatMap trailerWire) (.tLine (len + trailerLen tr)) []
  | [], len, _, _ => by simpa [trailerLen] using seg_nil _
  | f :: tr, len, h, hl => by
    have hf := h f (by simp)
    have hlen : trailerLen (f :: tr) = (f.1.length + 1 + f.2.length) + trailerLen tr := by
      simp [trailerLen]
    rw [hlen] at hl ⊢
    have h1 := seg_trailer_line f len hf.1 hf.2 (by omega)
    have h2 := seg_trailers tr (len + (f.1.length + 1 + f.2.length)) (fun g hg => h g (by simp [hg]))
      (by omega)
    have := seg_append h1 h2
    simpa [Nat.add_assoc] using this

/-- **Completeness.** A well-formed chunked body is read whole, ending in `done`, decoding exactly
its chunks' data. -/
theorem seg_chunked (cs : List Chunk) (zs x : Bytes) (tr : List (Bytes × Bytes))
    (h : chunkedOk cs zs x tr = true) :
    Seg ChunkSt.start (chunkedWire cs zs x tr) .done (cs.flatMap Chunk.data) := by
  simp only [chunkedOk, trailerOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    decide_eq_true_eq, and_assoc] at h
  obtain ⟨hcs, hz, hz0, hx, htr, hlen⟩ := h
  have h1 := seg_chunks cs hcs
  have h2 := seg_size_line zs x hz hx
  rw [hz0] at h2
  have h3 := seg_trailers tr 0 (fun f hf => by simpa using htr f hf) (by simpa using hlen)
  have hcr : (ChunkSt.tLine (0 + trailerLen tr)).step 13 = (.endLF, none) := by simp [ChunkSt.step]
  have hlf : ChunkSt.endLF.step 10 = (.done, none) := rfl
  have := seg_append (seg_append (seg_append h1 h2) h3) (seg_cons rfl hcr (seg_one rfl hlf))
  simpa [chunkedWire, crlf, ChunkSt.afterSize, ChunkSt.start, List.append_assoc] using this

theorem go_chunked (cs : List Chunk) (zs x : Bytes) (tr : List (Bytes × Bytes))
    (h : chunkedOk cs zs x tr = true) (rest : Bytes) :
    chunkGo ChunkSt.start (chunkedWire cs zs x tr ++ rest) =
      (.done, cs.flatMap Chunk.data, (chunkedWire cs zs x tr).length) := by
  have hs := seg_chunked cs zs x tr h
  unfold Seg at hs
  rw [go_append_full _ _ _ (by rw [hs]), hs, go_stopped .done rfl]
  simp

/-! ## Soundness: what the decoder has read is always a prefix the grammar allows -/

/-- Well-formed chunks. -/
def ChunksOk (cs : List Chunk) : Prop := ∀ c ∈ cs, c.ok = true

/-- Well-formed chunks and a well-formed last chunk. -/
def LastOk (cs : List Chunk) (zs x : Bytes) : Prop :=
  ChunksOk cs ∧ sizeDigitsOk zs = true ∧ hexValue zs = 0 ∧ extOk x = true

/-- Well-formed trailer fields (length not counted). -/
def FieldsOk (tr : List (Bytes × Bytes)) : Prop := ∀ f ∈ tr, isToken f.1 = true ∧ validValue f.2 = true

/-- What the bytes `p` read from `ChunkSt.start` (decoding `o`) must look like for the decoder
to be in each state: well-formed chunks, then the part of the grammar the state is in. -/
def ChunkInv : ChunkSt → Bytes → Bytes → Prop
  | .size acc n, p, o => ∃ cs ds, ChunksOk cs ∧ p = cs.flatMap Chunk.wire ++ ds ∧
      o = cs.flatMap Chunk.data ∧ ds.length = n ∧ n ≤ maxSizeDigits ∧
      (∀ c ∈ ds, (hexVal? c).isSome = true) ∧ hexValue ds = acc
  | .ext acc e len, p, o => ∃ cs ds x, ChunksOk cs ∧ p = cs.flatMap Chunk.wire ++ ds ++ x ∧
      o = cs.flatMap Chunk.data ∧ sizeDigitsOk ds = true ∧ hexValue ds = acc ∧ x ≠ [] ∧
      extRun .ws x = some e ∧ x.length = len ∧ len ≤ maxExt
  | .sizeLF acc, p, o => ∃ cs ds x, ChunksOk cs ∧ p = cs.flatMap Chunk.wire ++ ds ++ x ++ [13] ∧
      o = cs.flatMap Chunk.data ∧ sizeDigitsOk ds = true ∧ hexValue ds = acc ∧ extOk x = true
  | .data left, p, o => ∃ cs ds x d, ChunksOk cs ∧
      p = cs.flatMap Chunk.wire ++ ds ++ x ++ crlf ++ d ∧ o = cs.flatMap Chunk.data ++ d ∧
      sizeDigitsOk ds = true ∧ hexValue ds = d.length + left ∧ 1 ≤ left ∧ extOk x = true
  | .dataCR, p, o => ∃ cs, ∃ c : Chunk, ChunksOk cs ∧ c.ok = true ∧
      p = cs.flatMap Chunk.wire ++ c.size ++ c.ext ++ crlf ++ c.data ∧
      o = cs.flatMap Chunk.data ++ c.data
  | .dataLF, p, o => ∃ cs, ∃ c : Chunk, ChunksOk cs ∧ c.ok = true ∧
      p = cs.flatMap Chunk.wire ++ c.size ++ c.ext ++ crlf ++ c.data ++ [13] ∧
      o = cs.flatMap Chunk.data ++ c.data
  | .tLine len, p, o => ∃ cs zs x tr, LastOk cs zs x ∧ FieldsOk tr ∧
      p = cs.flatMap Chunk.wire ++ zs ++ x ++ crlf ++ tr.flatMap trailerWire ∧
      o = cs.flatMap Chunk.data ∧ trailerLen tr = len ∧ len ≤ maxTrailer
  | .tName len, p, o => ∃ cs zs x tr nm, LastOk cs zs x ∧ FieldsOk tr ∧
      p = cs.flatMap Chunk.wire ++ zs ++ x ++ crlf ++ tr.flatMap trailerWire ++ nm ∧
      o = cs.flatMap Chunk.data ∧ nm ≠ [] ∧ (∀ c ∈ nm, isTChar c = true) ∧
      trailerLen tr + nm.length = len ∧ len ≤ maxTrailer
  | .tValue len, p, o => ∃ cs zs x tr nm v, LastOk cs zs x ∧ FieldsOk tr ∧
      p = cs.flatMap Chunk.wire ++ zs ++ x ++ crlf ++ tr.flatMap trailerWire ++ nm ++ [58] ++ v ∧
      o = cs.flatMap Chunk.data ∧ isToken nm = true ∧ validValue v = true ∧
      trailerLen tr + (nm.length + 1 + v.length) = len ∧ len ≤ maxTrailer
  | .tLF len, p, o => ∃ cs zs x tr nm v, LastOk cs zs x ∧ FieldsOk tr ∧
      p = cs.flatMap Chunk.wire ++ zs ++ x ++ crlf ++ tr.flatMap trailerWire ++ nm ++ [58] ++ v ++
        [13] ∧
      o = cs.flatMap Chunk.data ∧ isToken nm = true ∧ validValue v = true ∧
      trailerLen tr + (nm.length + 1 + v.length) = len ∧ len ≤ maxTrailer
  | .endLF, p, o => ∃ cs zs x tr, chunkedOk cs zs x tr = true ∧
      p = cs.flatMap Chunk.wire ++ zs ++ x ++ crlf ++ tr.flatMap trailerWire ++ [13] ∧
      o = cs.flatMap Chunk.data
  | .done, p, o => ∃ cs zs x tr, chunkedOk cs zs x tr = true ∧ p = chunkedWire cs zs x tr ∧
      o = cs.flatMap Chunk.data
  | .err, _, _ => True

theorem hexValue_snoc (ds : Bytes) (c : UInt8) (v : Nat) (hv : hexVal? c = some v) :
    hexValue (ds ++ [c]) = hexValue ds * 16 + v := by
  simp [hexValue, List.foldl_append, hv]

theorem chunkedOk_iff (cs : List Chunk) (zs x : Bytes) (tr : List (Bytes × Bytes)) :
    chunkedOk cs zs x tr = true ↔ LastOk cs zs x ∧ FieldsOk tr ∧ trailerLen tr ≤ maxTrailer := by
  simp [chunkedOk, LastOk, ChunksOk, FieldsOk, trailerOk, and_assoc]

theorem inv_start : ChunkInv ChunkSt.start [] [] :=
  ⟨[], [], fun _ h => by simp at h, rfl, rfl, rfl, by decide, by simp, rfl⟩

theorem inv_step (s : ChunkSt) (p o : Bytes) (c : UInt8) (h : ChunkInv s p o)
    (hs : s.stopped = false) :
    ChunkInv (s.step c).1 (p ++ [c]) (o ++ (s.step c).2.toList) := by
  cases s with
  | size acc n =>
    obtain ⟨cs, ds, hcs, rfl, rfl, hdl, hn, hhex, hval⟩ := h
    rcases hv : hexVal? c with _ | v
    · by_cases h0 : n = 0
      · simp [ChunkSt.step, hv, h0, ChunkInv]
      · have hdsok : sizeDigitsOk ds = true := by
          simp only [sizeDigitsOk, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
            decide_eq_true_eq, List.all_eq_true]
          exact ⟨⟨fun e => h0 (by rw [← hdl, e]; rfl), by omega⟩, hhex⟩
        by_cases h13 : c = 13
        · subst h13
          simp only [ChunkSt.step, hv, h0, beq_iff_eq, if_false, if_true, Option.toList,
            List.append_nil]
          exact ⟨cs, ds, [], hcs, by simp, rfl, hdsok, hval, rfl⟩
        · rcases he : extStep .ws c with _ | e
          · simp [ChunkSt.step, hv, h0, h13, he, ChunkInv]
          · simp only [ChunkSt.step, hv, h0, h13, he, beq_iff_eq, if_false, Option.toList,
              List.append_nil]
            exact ⟨cs, ds, [c], hcs, by simp, rfl, hdsok, hval, by simp, by simp [extRun, he],
              rfl, by decide⟩
    · by_cases hlt : n < maxSizeDigits
      · simp only [ChunkSt.step, hv, hlt, if_true, Option.toList, List.append_nil]
        refine ⟨cs, ds ++ [c], hcs, by simp, rfl, by simp [hdl], by omega, ?_, ?_⟩
        · intro d hd
          rcases List.mem_append.mp hd with hd | hd
          · exact hhex d hd
          · simp at hd; subst hd; simp [hv]
        · rw [hexValue_snoc ds c v hv, hval]
      · simp [ChunkSt.step, hv, hlt, ChunkInv]
  | ext acc e len =>
    obtain ⟨cs, ds, x, hcs, rfl, rfl, hdsok, hval, hxne, hrun, hxl, hle⟩ := h
    by_cases h13 : c = 13
    · subst h13
      by_cases hend : extEnd e = true
      · simp only [ChunkSt.step, hend, beq_self_eq_true, if_true, Option.toList, List.append_nil]
        refine ⟨cs, ds, x, hcs, by simp, rfl, hdsok, hval, ?_⟩
        simp only [extOk, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
        right
        refine ⟨by omega, ?_⟩
        rw [hrun]; exact hend
      · simp [ChunkSt.step, hend, ChunkInv]
    · by_cases hlt : len < maxExt
      · rcases he : extStep e c with _ | e'
        · simp [ChunkSt.step, h13, hlt, he, ChunkInv]
        · simp only [ChunkSt.step, h13, hlt, he, beq_iff_eq, if_false, if_true, Option.toList,
            List.append_nil]
          refine ⟨cs, ds, x ++ [c], hcs, by simp, rfl, hdsok, hval, by simp, ?_, by simp [hxl],
            by omega⟩
          rw [extRun_append, hrun]
          simp [extRun, he]
      · simp [ChunkSt.step, h13, hlt, ChunkInv]
  | sizeLF acc =>
    obtain ⟨cs, ds, x, hcs, rfl, rfl, hdsok, hval, hx⟩ := h
    by_cases h10 : c = 10
    · subst h10
      by_cases h0 : acc = 0
      · subst h0
        simp only [ChunkSt.step, ChunkSt.afterSize, if_true, beq_self_eq_true, Option.toList,
          List.append_nil]
        exact ⟨cs, ds, x, [], ⟨hcs, hdsok, hval, hx⟩, fun _ h => by simp at h,
          by simp [crlf], rfl, rfl, by decide⟩
      · simp only [ChunkSt.step, ChunkSt.afterSize, if_true, beq_self_eq_true, beq_iff_eq, h0,
          if_false, Option.toList, List.append_nil]
        refine ⟨cs, ds, x, [], hcs, by simp [crlf], by simp, hdsok, by simp [hval], by omega, hx⟩
    · simp [ChunkSt.step, h10, ChunkInv]
  | data left =>
    obtain ⟨cs, ds, x, d, hcs, rfl, rfl, hdsok, hval, hl, hx⟩ := h
    by_cases h1 : left ≤ 1
    · simp only [ChunkSt.step, h1, if_true, Option.toList]
      refine ⟨cs, ⟨ds, x, d ++ [c]⟩, hcs, ?_, by simp, by simp⟩
      simp only [Chunk.ok, Bool.and_eq_true, beq_iff_eq]
      refine ⟨⟨⟨hdsok, ?_⟩, by simp⟩, hx⟩
      simp [hval]; omega
    · simp only [ChunkSt.step, h1, if_false, Option.toList]
      exact ⟨cs, ds, x, d ++ [c], hcs, by simp, by simp, hdsok, by simp [hval]; omega, by omega, hx⟩
  | dataCR =>
    obtain ⟨cs, ch, hcs, hch, rfl, rfl⟩ := h
    by_cases h13 : c = 13
    · subst h13
      simp only [ChunkSt.step, if_true, beq_self_eq_true, Option.toList, List.append_nil]
      exact ⟨cs, ch, hcs, hch, rfl, rfl⟩
    · simp [ChunkSt.step, h13, ChunkInv]
  | dataLF =>
    obtain ⟨cs, ch, hcs, hch, rfl, rfl⟩ := h
    by_cases h10 : c = 10
    · subst h10
      simp only [ChunkSt.step, if_true, beq_self_eq_true, Option.toList, List.append_nil]
      refine ⟨cs ++ [ch], [], ?_, by simp [Chunk.wire, crlf], by simp, rfl, by decide,
        by simp, rfl⟩
      intro d hd
      rcases List.mem_append.mp hd with hd | hd
      · exact hcs d hd
      · simp at hd; subst hd; exact hch
    · simp [ChunkSt.step, h10, ChunkInv]
  | tLine len =>
    obtain ⟨cs, zs, x, tr, hlast, hf, rfl, rfl, hlen, hle⟩ := h
    by_cases h13 : c = 13
    · subst h13
      simp only [ChunkSt.step, if_true, beq_self_eq_true, Option.toList, List.append_nil]
      exact ⟨cs, zs, x, tr, (chunkedOk_iff _ _ _ _).mpr ⟨hlast, hf, by omega⟩, by simp, rfl⟩
    · by_cases ht : isTChar c = true ∧ len < maxTrailer
      · simp only [ChunkSt.step, h13, ht.1, ht.2, beq_iff_eq, if_false, decide_true,
          Bool.and_self, if_true, Option.toList, List.append_nil]
        exact ⟨cs, zs, x, tr, [c], hlast, hf, by simp, rfl, by simp, by simpa using ht.1,
          by simp [hlen], by omega⟩
      · have : (isTChar c && decide (len < maxTrailer)) = false := by
          simpa [Bool.and_eq_true] using ht
        simp [ChunkSt.step, h13, this, ChunkInv]
  | tName len =>
    obtain ⟨cs, zs, x, tr, nm, hlast, hf, rfl, rfl, hne, ht, hlen, hle⟩ := h
    by_cases hok : (isTChar c || c == 58) = true ∧ len < maxTrailer
    · by_cases h58 : c = 58
      · subst h58
        simp only [ChunkSt.step, hok.2, decide_true, Bool.and_true, Bool.or_true, if_true,
          beq_self_eq_true, Option.toList, List.append_nil]
        refine ⟨cs, zs, x, tr, nm, [], hlast, hf, by simp, rfl, ?_, by simp [validValue],
          by simp; omega, by omega⟩
        simp only [isToken, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
          List.all_eq_true]
        exact ⟨hne, ht⟩
      · have htc : isTChar c = true := by simpa [h58] using hok.1
        simp only [ChunkSt.step, hok.2, htc, decide_true, Bool.and_true, Bool.true_or, if_true,
          beq_iff_eq, h58, if_false, Option.toList, List.append_nil]
        refine ⟨cs, zs, x, tr, nm ++ [c], hlast, hf, by simp, rfl, by simp, ?_, by simp; omega,
          by omega⟩
        intro d hd
        rcases List.mem_append.mp hd with hd | hd
        · exact ht d hd
        · simp at hd; subst hd; exact htc
    · have : ((isTChar c || c == 58) && decide (len < maxTrailer)) = false := by
        simpa [Bool.and_eq_true] using hok
      simp [ChunkSt.step, this, ChunkInv]
  | tValue len =>
    obtain ⟨cs, zs, x, tr, nm, v, hlast, hf, rfl, rfl, hn, hv, hlen, hle⟩ := h
    by_cases h13 : c = 13
    · subst h13
      simp only [ChunkSt.step, if_true, beq_self_eq_true, Option.toList, List.append_nil]
      exact ⟨cs, zs, x, tr, nm, v, hlast, hf, rfl, rfl, hn, hv, hlen, hle⟩
    · by_cases hok : fieldByteOk c = true ∧ len < maxTrailer
      · simp only [ChunkSt.step, h13, hok.1, hok.2, beq_iff_eq, if_false, decide_true,
          Bool.and_self, if_true, Option.toList, List.append_nil]
        refine ⟨cs, zs, x, tr, nm, v ++ [c], hlast, hf, by simp, rfl, hn, ?_, by simp; omega,
          by omega⟩
        simp only [validValue, List.all_append, Bool.and_eq_true] at hv ⊢
        exact ⟨hv, by simp [hok.1]⟩
      · have : (fieldByteOk c && decide (len < maxTrailer)) = false := by
          simpa [Bool.and_eq_true] using hok
        simp [ChunkSt.step, h13, this, ChunkInv]
  | tLF len =>
    obtain ⟨cs, zs, x, tr, nm, v, hlast, hf, rfl, rfl, hn, hv, hlen, hle⟩ := h
    by_cases h10 : c = 10
    · subst h10
      simp only [ChunkSt.step, if_true, beq_self_eq_true, Option.toList, List.append_nil]
      refine ⟨cs, zs, x, tr ++ [(nm, v)], hlast, ?_, by simp [trailerWire, crlf], rfl, ?_, hle⟩
      · intro f hf'
        rcases List.mem_append.mp hf' with hf' | hf'
        · exact hf f hf'
        · simp at hf'; subst hf'; exact ⟨hn, hv⟩
      · simp [trailerLen] at hlen ⊢; omega
    · simp [ChunkSt.step, h10, ChunkInv]
  | endLF =>
    obtain ⟨cs, zs, x, tr, hok, rfl, rfl⟩ := h
    by_cases h10 : c = 10
    · subst h10
      simp only [ChunkSt.step, if_true, beq_self_eq_true, Option.toList, List.append_nil]
      exact ⟨cs, zs, x, tr, hok, by simp [chunkedWire, crlf], rfl⟩
    · simp [ChunkSt.step, h10, ChunkInv]
  | done => simp [ChunkSt.stopped] at hs
  | err => simp [ChunkSt.stopped] at hs

theorem go_inv : ∀ (bs : Bytes) (s : ChunkSt) (p o : Bytes), ChunkInv s p o →
    ChunkInv (chunkGo s bs).1 (p ++ bs.take (chunkGo s bs).2.2) (o ++ (chunkGo s bs).2.1)
  | [], s, p, o, h => by simpa [chunkGo] using h
  | c :: cs, s, p, o, h => by
    by_cases hs : s.stopped = true
    · simpa [chunkGo, hs] using h
    · have hs' : s.stopped = false := by simpa using hs
      have := go_inv cs (s.step c).1 (p ++ [c]) (o ++ (s.step c).2.toList) (inv_step s p o c h hs')
      simp only [chunkGo, hs', Bool.false_eq_true, if_false, List.take_succ_cons]
      simpa [List.append_assoc] using this

/-- **Soundness.** If the decoder reaches `done`, the bytes it consumed are a well-formed chunked
body, and what it decoded is that body's data. -/
theorem go_done_sound (l : Bytes) (o : Bytes) (u : Nat)
    (h : chunkGo ChunkSt.start l = (.done, o, u)) :
    ∃ cs zs x tr, chunkedOk cs zs x tr = true ∧ l.take u = chunkedWire cs zs x tr ∧
      o = cs.flatMap Chunk.data := by
  have := go_inv l ChunkSt.start [] [] inv_start
  rw [h] at this
  simpa [ChunkInv] using this

end LeanNginx.Proofs
