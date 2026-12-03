import PROOF.LeanNginx.Proofs.Misc
import CODE.LeanNginx.Proxy
/-! Lemmas about the proxy wire format: the chunked decoder and the header lists. -/

set_option linter.unusedSimpArgs false

namespace LeanNginx.Proofs

/-! ## The chunked decoder -/

theorem feedAux_acc : ∀ (l : Bytes) (s : Dechunk) (acc : Bytes),
    Dechunk.feedAux s l acc = ((Dechunk.feedAux s l []).1, acc.reverse ++ (Dechunk.feedAux s l []).2)
  | [], s, acc => by simp [Dechunk.feedAux]
  | c :: l, s, acc => by
    simp only [Dechunk.feedAux]
    split
    · rename_i s' b _
      rw [feedAux_acc l s' (b :: acc), feedAux_acc l s' [b]]
      simp
    · rename_i s' _
      exact feedAux_acc l s' acc

theorem feed_nil (s : Dechunk) : s.feed [] = (s, []) := rfl

theorem feed_cons (s : Dechunk) (c : UInt8) (l : Bytes) :
    s.feed (c :: l) = (((s.step c).1.feed l).1, (s.step c).2.toList ++ ((s.step c).1.feed l).2) := by
  simp only [Dechunk.feed, Dechunk.feedAux]
  split
  · rename_i s' b h
    rw [feedAux_acc, h]; simp
  · rename_i s' h
    rw [h]; simp

/-- Feeding is incremental: feeding `a ++ b` is feeding `a`, then `b` from where `a` left off. -/
theorem feed_append : ∀ (a b : Bytes) (s : Dechunk),
    s.feed (a ++ b) = ((((s.feed a).1).feed b).1, (s.feed a).2 ++ (((s.feed a).1).feed b).2)
  | [], b, s => by simp [feed_nil]
  | c :: a, b, s => by
    rw [List.cons_append, feed_cons, feed_cons, feed_append a b]
    simp

theorem feed_done : ∀ (l : Bytes), Dechunk.done.feed l = (.done, [])
  | [] => rfl
  | c :: l => by rw [feed_cons]; simp [Dechunk.step, feed_done l]

theorem feed_digits : ∀ (ds rest : Bytes) (acc n : Nat), (∀ c ∈ ds, (hexVal? c).isSome = true) →
    n + ds.length ≤ maxChunkDigits →
    (Dechunk.size acc n).feed (ds ++ rest) =
      (Dechunk.size (ds.foldl (fun a c => a * 16 + (hexVal? c).getD 0) acc) (n + ds.length)).feed rest
  | [], rest, acc, n, _, _ => by simp
  | c :: ds, rest, acc, n, hh, hl => by
    have hc : (hexVal? c).isSome = true := hh c (by simp)
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hc
    rw [List.cons_append, feed_cons]
    simp only [Dechunk.step, hv]
    have hlt : n < maxChunkDigits := by simp at hl; omega
    simp only [hlt, ↓reduceIte, Option.toList_none, List.nil_append]
    rw [feed_digits ds rest (acc * 16 + v) (n + 1) (fun x hx => hh x (by simp [hx]))
      (by simp at hl; omega)]
    simp [hv, Nat.add_assoc, Nat.add_comm 1]

theorem step_data_one (c : UInt8) : (Dechunk.data 1).step c = (.dataCR, some c) := rfl

theorem step_data_succ (k : Nat) (hk : k ≠ 0) (c : UInt8) :
    (Dechunk.data (k + 1)).step c = (.data k, some c) := by
  simp only [Dechunk.step]
  rw [if_neg (by omega)]
  simp

theorem step_size_cr (acc n : Nat) (hn : n ≠ 0) : (Dechunk.size acc n).step 13 = (.ext acc, none) := by
  have h13 : hexVal? 13 = none := by decide
  simp only [Dechunk.step, h13]
  rw [if_neg (by simpa using hn)]
  rfl

theorem step_ext_lf (acc : Nat) : (Dechunk.ext acc).step 10 = (Dechunk.afterSize acc, none) := rfl
theorem step_dataCR_cr : Dechunk.dataCR.step 13 = (.dataLF, none) := rfl
theorem step_dataLF_lf : Dechunk.dataLF.step 10 = (.size 0 0, none) := rfl

theorem feed_step_none (s s' : Dechunk) (c : UInt8) (l : Bytes) (h : s.step c = (s', none)) :
    s.feed (c :: l) = s'.feed l := by
  rw [feed_cons, h]; simp

theorem feed_data : ∀ (d rest : Bytes), d ≠ [] →
    (Dechunk.data d.length).feed (d ++ rest) =
      ((Dechunk.dataCR.feed rest).1, d ++ (Dechunk.dataCR.feed rest).2)
  | [], _, h => absurd rfl h
  | [c], rest, _ => by
    rw [List.cons_append, feed_cons, List.length_singleton, step_data_one]; simp
  | c :: c' :: d, rest, _ => by
    have ih := feed_data (c' :: d) rest (by simp)
    rw [List.cons_append, feed_cons, show (c :: c' :: d).length = (c' :: d).length + 1 from rfl,
      step_data_succ _ (by simp)]
    simp only
    rw [ih]
    simp

/-- A well-formed chunk: a non-empty run of at most 16 hex digits whose value is the length of
the (non-empty) data. -/
def GoodChunk (ch : Bytes × Bytes) : Prop :=
  ch.1 ≠ [] ∧ ch.1.length ≤ maxChunkDigits ∧ (∀ c ∈ ch.1, (hexVal? c).isSome = true) ∧
    hexNum ch.1 = ch.2.length ∧ ch.2 ≠ []

theorem feed_chunk (ds d rest : Bytes) (h : GoodChunk (ds, d)) :
    Dechunk.start.feed (encodeChunk ds d ++ rest) =
      ((Dechunk.start.feed rest).1, d ++ (Dechunk.start.feed rest).2) := by
  obtain ⟨hne, hlen, hhex, hnum, hd⟩ := h
  have e : encodeChunk ds d ++ rest = ds ++ (13 :: 10 :: (d ++ (13 :: 10 :: rest))) := by
    simp [encodeChunk, crlf]
  rw [e, Dechunk.start, feed_digits ds _ 0 0 hhex (by simpa using hlen)]
  have hfold : ds.foldl (fun a c => a * 16 + (hexVal? c).getD 0) 0 = d.length := hnum
  rw [hfold]
  have hn : 0 + ds.length ≠ 0 := by simp [List.length_eq_zero_iff, hne]
  have hdl : d.length ≠ 0 := by simp [List.length_eq_zero_iff, hd]
  rw [feed_step_none _ _ _ _ (step_size_cr _ _ hn), feed_step_none _ _ _ _ (step_ext_lf _)]
  have ha : Dechunk.afterSize d.length = .data d.length := by simp [Dechunk.afterSize, hdl]
  rw [ha, feed_data d _ hd, feed_step_none _ _ _ _ step_dataCR_cr,
    feed_step_none _ _ _ _ step_dataLF_lf]

/-- **Round trip.** The decoder gives back exactly the data of well-formed chunks, ends in
`done` after the last chunk (`0`, CRLF, no trailers, CRLF), and ignores what follows. -/
theorem dechunk_roundtrip : ∀ (cs : List (Bytes × Bytes)) (rest : Bytes), (∀ ch ∈ cs, GoodChunk ch) →
    Dechunk.start.feed (cs.flatMap (fun ch => encodeChunk ch.1 ch.2) ++ b!"0\r\n\r\n" ++ rest) =
      (.done, cs.flatMap (·.2))
  | [], rest, _ => by
    simp only [List.flatMap_nil, List.nil_append, Dechunk.start]
    rw [show b!"0\r\n\r\n" ++ rest = 48 :: 13 :: 10 :: 13 :: 10 :: rest by rfl]
    rw [feed_step_none _ (.size 0 1) _ _ rfl, feed_step_none _ (.ext 0) _ _ rfl,
      feed_step_none _ (.trailer true) _ _ rfl, feed_step_none _ (.trailer true) _ _ rfl,
      feed_step_none _ .done _ _ rfl, feed_done]
  | ch :: cs, rest, h => by
    simp only [List.flatMap_cons, List.append_assoc]
    rw [feed_chunk ch.1 ch.2 _ (h ch (by simp))]
    have := dechunk_roundtrip cs rest (fun c hc => h c (by simp [hc]))
    simp only [List.append_assoc] at this
    rw [this]

/-! ## Counted relay -/

theorem relayCounted_take : ∀ (n : Nat) (cs : List Bytes), relayCounted n cs = cs.flatten.take n
  | n, [] => by simp [relayCounted]
  | n, c :: cs => by
    simp only [relayCounted, relayTake, List.flatten_cons, List.take_append, relayCounted_take _ cs]
    rcases Nat.le_total n c.length with h | h
    · rw [Nat.min_eq_left h]
      congr 2
      omega
    · rw [Nat.min_eq_right h, List.take_of_length_le (Nat.le_refl _), List.take_of_length_le h]

end LeanNginx.Proofs
