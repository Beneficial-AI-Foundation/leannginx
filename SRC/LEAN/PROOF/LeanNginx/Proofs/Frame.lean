import PROOF.LeanNginx.Proofs.Misc
import CODE.LeanNginx.Serve
/-! Lemmas about request framing (`frame`). -/

set_option linter.unusedSimpArgs false

namespace LeanNginx.Proofs

theorem list_split5 {α} (l : List α) (a b c d : Nat) (h1 : a ≤ b) (h2 : b ≤ c) (h3 : c ≤ d) :
    l = l.take a ++ l.extract a b ++ l.extract b c ++ l.extract c d ++ l.drop d := by
  have e1 : l.take b = l.take a ++ l.extract a b := by
    rw [List.extract_eq_take_drop, ← List.take_add, Nat.add_sub_cancel' h1]
  have e2 : l.take c = l.take b ++ l.extract b c := by
    rw [List.extract_eq_take_drop, ← List.take_add, Nat.add_sub_cancel' h2]
  have e3 : l.take d = l.take c ++ l.extract c d := by
    rw [List.extract_eq_take_drop, ← List.take_add, Nat.add_sub_cancel' h3]
  rw [← e1, ← e2, ← e3, List.take_append_drop]

theorem size_eq (b : ByteArray) : b.size = b.data.toList.length := by
  rw [Array.length_toList]; rfl

theorem get!_eq (b : ByteArray) (i : Nat) (h : i < b.size) :
    b.get! i = b.data.toList[i]'(by rw [← size_eq]; exact h) := by
  cases b with
  | mk data =>
    simp only [ByteArray.get!, Array.getElem_toList]
    exact getElem!_pos data i h

theorem skipNL_step (b : ByteArray) (i : Nat) :
    skipNL b i = if i < b.size then (if isNL (b.get! i) then skipNL b (i+1) else i) else i := by
  rw [skipNL]; split <;> simp_all

theorem skipNL_spec (b : ByteArray) :
    ∀ i, i ≤ skipNL b i ∧ (i ≤ b.size → skipNL b i ≤ b.size) ∧
      ∀ j, i ≤ j → j < skipNL b i → j < b.size ∧ isNL (b.get! j) = true := by
  intro i
  induction i using skipNL.induct (b := b) with
  | case1 i hi hnl ih =>
    rw [skipNL_step, if_pos hi, if_pos hnl]
    obtain ⟨h1, h2, h3⟩ := ih
    refine ⟨by omega, fun _ => h2 (by omega), fun j hj1 hj2 => ?_⟩
    rcases Nat.eq_or_lt_of_le hj1 with rfl | hj
    · exact ⟨hi, hnl⟩
    · exact h3 j hj hj2
  | case2 i hi hnl =>
    rw [skipNL_step, if_pos hi, if_neg hnl]
    exact ⟨Nat.le_refl _, fun _ => Nat.le_of_lt hi, fun j h1 h2 => absurd h2 (by omega)⟩
  | case3 i hi =>
    rw [skipNL_step, if_neg hi]
    exact ⟨Nat.le_refl _, fun h => h, fun j h1 h2 => absurd h2 (by omega)⟩

theorem headEndAt_sep (b : ByteArray) (i e : Nat) (h : headEndAt b i = some e) :
    b.data.toList.extract i e = [10, 10] ∨ b.data.toList.extract i e = [10, 13, 10] := by
  have hb := headEndAt_bound b i e h
  have hs : b.size = b.data.toList.length := size_eq b
  unfold headEndAt at h
  split at h
  · rename_i h0
    split at h
    · rename_i h1
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h1
      cases h
      left
      rw [List.extract_eq_take_drop, List.drop_eq_getElem_cons (by omega),
        List.drop_eq_getElem_cons (by omega)]
      simp only [Nat.add_sub_cancel_left, List.take_succ_cons, List.take_zero]
      rw [get!_eq b i (by omega)] at h0
      rw [get!_eq b (i + 1) (by omega)] at h1
      simp only [beq_iff_eq] at h0
      rw [h0, h1.2]
    · split at h
      · rename_i _ h2
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h2
        cases h
        right
        rw [List.extract_eq_take_drop, List.drop_eq_getElem_cons (by omega),
          List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega)]
        simp only [Nat.add_sub_cancel_left, List.take_succ_cons, List.take_zero]
        rw [get!_eq b i (by omega)] at h0
        rw [get!_eq b (i + 1) (by omega)] at h2
        rw [get!_eq b (i + 2) (by omega)] at h2
        simp only [beq_iff_eq] at h0
        rw [h0, h2.1.2, h2.2]
      · cases h
  · cases h

theorem take_all_nl (b : ByteArray) (s : Nat) (h : ∀ j, j < s → j < b.size ∧ isNL (b.get! j) = true) :
    ∀ c ∈ b.data.toList.take s, c = 10 ∨ c = 13 := by
  intro c hc
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
  have hjs : j < s := by simp at hj; omega
  obtain ⟨hjb, hnl⟩ := h j hjs
  rw [List.getElem_take, ← get!_eq b j hjb]
  simp only [isNL, Bool.or_eq_true, beq_iff_eq] at hnl
  exact hnl

/-- No head ends at or after the first non-empty-line byte and before `k`. -/
def NoEndBefore (b : ByteArray) (k : Nat) : Prop :=
  ∀ j, skipNL b 0 ≤ j → j < k → headEndAt b j = none

theorem findHeadEndFrom_skip (b : ByteArray) :
    ∀ n i j, j - i = n → i ≤ j → (∀ x, i ≤ x → x < j → headEndAt b x = none) →
      findHeadEndFrom b i = findHeadEndFrom b j := by
  intro n
  induction n with
  | zero => intro i j h1 h2 _; have : i = j := by omega
            subst this; rfl
  | succ n ih =>
    intro i j h1 h2 h3
    rw [findHeadEndFrom]
    split
    · rw [h3 i (Nat.le_refl _) (by omega)]
      exact ih (i + 1) j (by omega) (by omega) (fun x hx1 hx2 => h3 x (by omega) hx2)
    · rename_i hi
      rw [findHeadEndFrom, if_neg (by omega)]

theorem findHeadEndFrom_none (b : ByteArray) :
    ∀ n i, b.size - i = n → findHeadEndFrom b i = none → ∀ j, i ≤ j → j < b.size → headEndAt b j = none := by
  intro n
  induction n with
  | zero => intro i h1 _ j h2 h3; omega
  | succ n ih =>
    intro i h1 h j hj1 hj2
    rw [findHeadEndFrom, if_pos (by omega)] at h
    split at h
    · cases h
    · rename_i he
      rcases Nat.eq_or_lt_of_le hj1 with rfl | hj
      · exact he
      · exact ih (i + 1) (by omega) h j (by omega) hj2

theorem get!_append (b d : ByteArray) (i : Nat) (h : i < b.size) : (b ++ d).get! i = b.get! i := by
  rw [get!_eq b i h, get!_eq (b ++ d) i (by rw [ByteArray.size_append]; omega)]
  simp only [ByteArray.data_append, Array.toList_append]
  rw [List.getElem_append_left]

theorem headEndAt_append (b d : ByteArray) (j : Nat) (h : j + 2 < b.size) :
    headEndAt (b ++ d) j = headEndAt b j := by
  have hs : (b ++ d).size = b.size + d.size := ByteArray.size_append
  unfold headEndAt
  rw [get!_append b d j (by omega), get!_append b d (j + 1) (by omega),
    get!_append b d (j + 2) (by omega)]
  have e1 : (decide (j + 1 < (b ++ d).size)) = decide (j + 1 < b.size) := by
    simp only [decide_eq_decide]; omega
  have e2 : (decide (j + 2 < (b ++ d).size)) = decide (j + 2 < b.size) := by
    simp only [decide_eq_decide]; omega
  rw [e1, e2]

theorem skipNL_append (b d : ByteArray) :
    ∀ i, i ≤ b.size → skipNL b i ≤ skipNL (b ++ d) i := by
  intro i
  induction i using skipNL.induct (b := b) with
  | case1 i hi hnl ih =>
    intro _
    have hs : i < (b ++ d).size := by rw [ByteArray.size_append]; omega
    rw [skipNL_step, if_pos hi, if_pos hnl, skipNL_step (b ++ d) i, if_pos hs,
      get!_append b d i hi, if_pos hnl]
    exact ih (by omega)
  | case2 i hi hnl =>
    intro _
    rw [skipNL_step, if_pos hi, if_neg hnl]
    exact (skipNL_spec (b ++ d) i).1
  | case3 i hi =>
    intro _
    rw [skipNL_step, if_neg hi]
    exact (skipNL_spec (b ++ d) i).1

end LeanNginx.Proofs
