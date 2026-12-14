import LeanNginx.Proofs.Frame
/-! Framing depends only on the bytes it framed: two buffers that agree below a position give the
same head end, the same skipped empty lines and the same head bytes before it. Used by
`SpecChunked.frame_chunked_prefix` (the request of a chunked body does not depend on the body). -/

set_option linter.unusedSimpArgs false

namespace LeanNginx.Proofs
open LeanNginx

/-- `b1` and `b2` both hold at least `n` bytes and agree on the first `n`. -/
def AgreeBelow (b1 b2 : ByteArray) (n : Nat) : Prop :=
  ∀ i, i < n → i < b1.size ∧ i < b2.size ∧ b1.get! i = b2.get! i

theorem AgreeBelow.symm {b1 b2 : ByteArray} {n : Nat} (h : AgreeBelow b1 b2 n) : AgreeBelow b2 b1 n :=
  fun i hi => ⟨(h i hi).2.1, (h i hi).1, (h i hi).2.2.symm⟩

theorem headEndAt_range (b : ByteArray) (j e : Nat) (h : headEndAt b j = some e) :
    j + 2 ≤ e ∧ e ≤ j + 3 := by
  unfold headEndAt at h
  split at h
  · split at h
    · cases h; omega
    · split at h
      · cases h; omega
      · cases h
  · cases h

theorem headEndAt_agree_some (b1 b2 : ByteArray) (n : Nat) (hag : AgreeBelow b1 b2 n) (j e : Nat)
    (h : headEndAt b1 j = some e) (he : e ≤ n) : headEndAt b2 j = some e := by
  have hr := headEndAt_range b1 j e h
  obtain ⟨_, _, a0⟩ := hag j (by omega)
  obtain ⟨h11, h12, a1⟩ := hag (j + 1) (by omega)
  unfold headEndAt at h ⊢
  rw [← a0]
  by_cases h0 : (b1.get! j == 10) = true
  · rw [if_pos h0] at h ⊢
    by_cases c1 : (decide (j + 1 < b1.size) && b1.get! (j + 1) == 10) = true
    · rw [if_pos c1] at h
      cases h
      have c1' : (decide (j + 1 < b2.size) && b2.get! (j + 1) == 10) = true := by
        rw [← a1]
        simp only [Bool.and_eq_true, decide_eq_true_eq] at c1 ⊢
        exact ⟨h12, c1.2⟩
      rw [if_pos c1']
    · rw [if_neg c1] at h
      by_cases c2 : (decide (j + 2 < b1.size) && b1.get! (j + 1) == 13 && b1.get! (j + 2) == 10) = true
      · rw [if_pos c2] at h
        cases h
        obtain ⟨_, h22, a2⟩ := hag (j + 2) (by omega)
        have c1' : ¬ (decide (j + 1 < b2.size) && b2.get! (j + 1) == 10) = true := by
          rw [← a1]
          simp only [Bool.and_eq_true, decide_eq_true_eq] at c1 ⊢
          exact fun hh => c1 ⟨h11, hh.2⟩
        have c2' : (decide (j + 2 < b2.size) && b2.get! (j + 1) == 13 && b2.get! (j + 2) == 10) =
            true := by
          rw [← a1, ← a2]
          simp only [Bool.and_eq_true, decide_eq_true_eq] at c2 ⊢
          exact ⟨⟨h22, c2.1.2⟩, c2.2⟩
        rw [if_neg c1', if_pos c2']
      · rw [if_neg c2] at h; cases h
  · rw [if_neg h0] at h; cases h

theorem headEndAt_agree_none (b1 b2 : ByteArray) (n : Nat) (hag : AgreeBelow b1 b2 n) (j : Nat)
    (h : headEndAt b1 j = none) (hj : j + 3 ≤ n) : headEndAt b2 j = none := by
  cases h2 : headEndAt b2 j with
  | none => rfl
  | some e =>
    have hr := headEndAt_range b2 j e h2
    have := headEndAt_agree_some b2 b1 n hag.symm j e h2 (by omega)
    rw [h] at this; cases this

theorem skipNL_agree (b1 b2 : ByteArray) (n : Nat) (hag : AgreeBelow b1 b2 n) :
    ∀ i, skipNL b1 i < n → skipNL b2 i = skipNL b1 i := by
  intro i
  induction i using skipNL.induct (b := b1) with
  | case1 i hi hnl ih =>
    intro h
    rw [skipNL_step b1 i, if_pos hi, if_pos hnl] at h ⊢
    have hle := (skipNL_spec b1 (i + 1)).1
    obtain ⟨_, h2, a⟩ := hag i (by omega)
    rw [skipNL_step b2 i, if_pos h2, ← a, if_pos hnl]
    exact ih h
  | case2 i hi hnl =>
    intro h
    rw [skipNL_step b1 i, if_pos hi, if_neg hnl] at h ⊢
    obtain ⟨_, h2, a⟩ := hag i h
    rw [skipNL_step b2 i, if_pos h2, ← a, if_neg hnl]
  | case3 i hi =>
    intro h
    rw [skipNL_step b1 i, if_neg hi] at h
    exact absurd (hag i h).1 hi

theorem findHeadEndFrom_agree (b1 b2 : ByteArray) (n : Nat) (hag : AgreeBelow b1 b2 n) :
    ∀ k i, b1.size - i = k → ∀ hl e, findHeadEndFrom b1 i = some (hl, e) → e ≤ n →
      findHeadEndFrom b2 i = some (hl, e) := by
  intro k
  induction k with
  | zero =>
    intro i hk hl e h _
    rw [findHeadEndFrom, if_neg (by omega)] at h
    cases h
  | succ k ih =>
    intro i hk hl e h hen
    have hfirst := findHeadEndFrom_first b1 _ i rfl hl e h
    have hr := headEndAt_range b1 hl e hfirst.2.2.1
    rw [findHeadEndFrom, if_pos (by omega)] at h
    obtain ⟨_, hi2, _⟩ := hag i (by omega)
    rw [findHeadEndFrom, if_pos hi2]
    split at h
    · rename_i e' he'
      cases h
      rw [headEndAt_agree_some b1 b2 n hag i e he' hen]
    · rename_i hnone
      have hlt : i < hl := by
        rcases Nat.eq_or_lt_of_le hfirst.1 with heq | hlt
        · subst heq
          rw [hfirst.2.2.1] at hnone
          cases hnone
        · exact hlt
      rw [headEndAt_agree_none b1 b2 n hag i hnone (by omega)]
      exact ih (i + 1) (by omega) hl e h hen

theorem extract_agree (b1 b2 : ByteArray) (n s e : Nat) (hag : AgreeBelow b1 b2 n) (he : e ≤ n) :
    (b1.extract s e).data.toList = (b2.extract s e).data.toList := by
  rw [ByteArray.data_extract, Array.toList_extract, ByteArray.data_extract, Array.toList_extract]
  have hs1 : e ≤ b1.data.toList.length := by
    rw [← size_eq]
    rcases Nat.eq_zero_or_pos e with h0 | hpos
    · omega
    · have := (hag (e - 1) (by omega)).1; omega
  have hs2 : e ≤ b2.data.toList.length := by
    rw [← size_eq]
    rcases Nat.eq_zero_or_pos e with h0 | hpos
    · omega
    · have := (hag (e - 1) (by omega)).2.1; omega
  simp only [List.extract_eq_take_drop]
  apply List.ext_getElem
  · simp only [List.length_take, List.length_drop]; omega
  · intro k hk1 hk2
    simp only [List.getElem_take, List.getElem_drop]
    simp only [List.length_take, List.length_drop] at hk1
    obtain ⟨i1, i2, a⟩ := hag (s + k) (by omega)
    rw [get!_eq b1 _ i1, get!_eq b2 _ i2] at a
    exact a

/-- A buffer agrees with any buffer that starts with its first `n` bytes. -/
theorem agree_prefix (buf d : ByteArray) (n : Nat) (hn : n ≤ buf.size) :
    AgreeBelow buf (buf.extract 0 n ++ d) n := by
  intro i hi
  have hsz : (buf.extract 0 n).size = n := by simp [ByteArray.size_extract]; omega
  refine ⟨by omega, by rw [ByteArray.size_append]; omega, ?_⟩
  rw [get!_append _ _ i (by omega)]
  rw [get!_eq buf i (by omega), get!_eq (buf.extract 0 n) i (by omega)]
  simp [ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop]

end LeanNginx.Proofs
