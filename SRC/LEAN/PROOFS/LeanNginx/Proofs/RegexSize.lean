import LeanNginx.Proofs.Regex
/-! Size of one derivative step: `(r.deriv x).size ≤ 2 · r.size²`. -/

set_option linter.unusedSimpArgs false

namespace LeanNginx.Proofs
open LeanNginx

/-- Total size of a list of alternatives, plus one per alternative. -/
def sizes (L : List Re) : Nat := (L.map Re.size).sum + L.length

theorem sizes_nil : sizes [] = 0 := rfl
theorem sizes_cons (r : Re) (L : List Re) : sizes (r :: L) = r.size + sizes L + 1 := by
  simp [sizes]; omega
theorem sizes_append (a b : List Re) : sizes (a ++ b) = sizes a + sizes b := by
  simp [sizes]; omega

theorem size_pos : ∀ r : Re, 1 ≤ r.size
  | .none | .eps | .cls _ => by simp [Re.size]
  | .seq _ _ | .alt _ _ | .star _ => by simp [Re.size]

theorem sizes_insByKey (x : Re) : ∀ L, sizes (insByKey x L) = sizes (x :: L)
  | [] => rfl
  | y :: ys => by
    simp only [insByKey]
    split
    · rfl
    · rw [sizes_cons, sizes_insByKey x ys, sizes_cons, sizes_cons, sizes_cons]; omega

theorem sizes_sortByKey : ∀ L, sizes (sortByKey L) = sizes L
  | [] => rfl
  | x :: xs => by rw [sortByKey, sizes_insByKey, sizes_cons, sizes_cons, sizes_sortByKey xs]

theorem sizes_filter (p : Re → Bool) : ∀ L, sizes (L.filter p) ≤ sizes L
  | [] => Nat.le_refl _
  | x :: xs => by
    have := sizes_filter p xs
    simp only [List.filter_cons]
    split
    · rw [sizes_cons, sizes_cons]; omega
    · rw [sizes_cons]; omega

theorem sizes_eraseDups : ∀ n (L : List Re), L.length ≤ n → sizes L.eraseDups ≤ sizes L
  | _, [], _ => Nat.le_refl _
  | n + 1, x :: xs, h => by
    rw [List.eraseDups_cons, sizes_cons, sizes_cons]
    have h1 := sizes_filter (fun b => !b == x) xs
    have h2 := sizes_eraseDups n (xs.filter fun b => !b == x)
      (Nat.le_trans (List.length_filter_le _ _) (by simp at h; omega))
    omega
  | 0, _ :: _, h => by simp at h

theorem size_altOf : ∀ L : List Re, (altOf L).size ≤ sizes L + 1
  | [] => by simp [altOf, Re.size, sizes]
  | [r] => by simp [altOf, sizes]; omega
  | r :: s :: rs => by
    have := size_altOf (s :: rs)
    show (Re.alt r (altOf (s :: rs))).size ≤ _
    rw [Re.size, sizes_cons]; omega

theorem sizes_altList : ∀ r : Re, sizes r.altList ≤ r.size + 1
  | .alt a b => by
    have := sizes_altList a; have := sizes_altList b
    simp only [Re.altList, sizes_append, Re.size]; omega
  | .none | .eps | .cls _ | .seq _ _ | .star _ => by simp [Re.altList, sizes]

theorem size_mkAlt (a b : Re) : (mkAlt a b).size ≤ a.size + b.size + 3 := by
  unfold mkAlt
  split
  · omega
  · omega
  · have h1 := size_altOf ((sortByKey (a.altList ++ b.altList)).eraseDups)
    have h2 := sizes_eraseDups _ (sortByKey (a.altList ++ b.altList)) (Nat.le_refl _)
    have h3 := sizes_sortByKey (a.altList ++ b.altList)
    have h4 := sizes_altList a
    have h5 := sizes_altList b
    rw [sizes_append] at h3
    omega

theorem size_mkSeq (a b : Re) : (mkSeq a b).size ≤ a.size + b.size + 1 := by
  unfold mkSeq
  split <;> simp [Re.size] <;> omega

/-- **One derivative step at most squares the size** (times two): `(r.deriv x).size ≤ 2·size²`.
With the compile-time cap (`compileRegex_size`) this bounds the work of the first matching
step; for later steps, `derivs_deriv_size` (`Proofs/RegexStates.lean`) bounds every step by the
pattern's `stateBound` (finitely many distinct derivatives, by Brzozowski's theorem and the
normalisation in `mkAlt`). -/
theorem deriv_size (x : UInt8) : ∀ r : Re, (r.deriv x).size ≤ 2 * r.size * r.size
  | .none => by simp [Re.deriv, Re.size]
  | .eps => by simp [Re.deriv, Re.size]
  | .cls c => by simp only [Re.deriv]; split <;> simp [Re.size]
  | .seq a b => by
    have ha := deriv_size x a; have hb := deriv_size x b
    have pa := size_pos a; have pb := size_pos b
    have hab : a.size * b.size ≥ 1 := Nat.mul_le_mul pa pb
    simp only [Re.deriv, Re.size]
    split
    · have h1 := size_mkAlt (mkSeq (a.deriv x) b) (b.deriv x)
      have h2 := size_mkSeq (a.deriv x) b
      simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one] at *
      omega
    · have h2 := size_mkSeq (a.deriv x) b
      simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one] at *
      omega
  | .alt a b => by
    have ha := deriv_size x a; have hb := deriv_size x b
    have pa := size_pos a; have pb := size_pos b
    have hab : a.size * b.size ≥ 1 := Nat.mul_le_mul pa pb
    have h1 := size_mkAlt (a.deriv x) (b.deriv x)
    simp only [Re.deriv, Re.size]
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one] at *
    omega
  | .star a => by
    have ha := deriv_size x a
    have pa := size_pos a
    have h2 := size_mkSeq (a.deriv x) (.star a)
    simp only [Re.deriv, Re.size] at *
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one] at *
    omega

end LeanNginx.Proofs
