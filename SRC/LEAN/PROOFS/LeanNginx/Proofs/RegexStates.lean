import LeanNginx.Proofs.RegexSize
/-! # The matcher holds one of finitely many states (Brzozowski's theorem for `mkAlt`)

For every regex `r`, `r.derivStates` (`Regex.lean`) is an explicit finite list, and the matcher's
state after any input `w`, `r.derivs w`, is in it (`derivs_mem_derivStates`). Hence its size is
bounded by `r.stateBound`, a constant of the pattern, and so is the work of each matching step
(`derivs_deriv_size`).

The proof: a state is `r`, one of finitely many "extra" terms, or an alternation of at most `|A|`
distinct atoms from a finite list `A` (`Re.parts`). Derivatives of atoms are states again
(`Closed`), and `mkAlt` flattens, sorts and de-duplicates its alternatives, so the derivative of
an alternation of atoms is again an alternation of at most `|A|` distinct atoms (`mkAlt_mem`,
`deriv_mem_of_atoms`). Without `eraseDups` in `mkAlt` this fails: `(a|aa)*` would grow. -/

set_option linter.unusedSimpArgs false

namespace LeanNginx.Proofs
open LeanNginx

/-! ## Words over a list -/

theorem mem_wordsUpTo (A : List Re) : ∀ (n : Nat) (l : List Re),
    l ∈ wordsUpTo A n ↔ (∀ y ∈ l, y ∈ A) ∧ l.length ≤ n
  | 0, l => by
    cases l with
    | nil => simp [wordsUpTo]
    | cons y ys => simp [wordsUpTo]
  | n + 1, l => by
    cases l with
    | nil => simp [wordsUpTo]
    | cons y ys =>
      have ih := mem_wordsUpTo A n ys
      simp only [wordsUpTo, List.mem_cons, List.mem_flatMap, List.mem_map, List.length_cons]
      constructor
      · rintro (h | ⟨a, ha, l', hl', he⟩)
        · cases h
        · cases he
          obtain ⟨h1, h2⟩ := ih.mp hl'
          refine ⟨?_, by omega⟩
          intro z hz
          rcases hz with rfl | hz
          · exact ha
          · exact h1 z hz
      · rintro ⟨h1, h2⟩
        refine Or.inr ⟨y, h1 y (Or.inl rfl), ys, ih.mpr ⟨fun z hz => h1 z (Or.inr hz), by omega⟩, rfl⟩

theorem nodup_eraseDups_aux : ∀ (n : Nat) (l : List Re), l.length ≤ n → l.eraseDups.Nodup
  | _, [], _ => by simp
  | n + 1, x :: xs, h => by
    rw [List.eraseDups_cons, List.nodup_cons]
    refine ⟨?_, nodup_eraseDups_aux n _ (Nat.le_trans (List.length_filter_le _ _) (by simp at h; omega))⟩
    rw [List.mem_eraseDups, List.mem_filter]
    intro ⟨_, hx⟩
    simp at hx
  | 0, _ :: _, h => by simp at h

theorem nodup_eraseDups (l : List Re) : l.eraseDups.Nodup :=
  nodup_eraseDups_aux _ l (Nat.le_refl _)

/-- An alternation of distinct members of `A` is in `altsOver A`. -/
theorem altOf_mem_altsOver {A l : List Re} (hl : ∀ y ∈ l, y ∈ A) (hn : l.Nodup) :
    altOf l ∈ altsOver A := by
  unfold altsOver
  exact List.mem_map.mpr ⟨l, (mem_wordsUpTo A _ l).mpr ⟨hl, List.Nodup.length_le_of_subset hn hl⟩, rfl⟩

theorem atom_mem_altsOver {A : List Re} {e : Re} (he : e ∈ A) : e ∈ altsOver A := by
  have := altOf_mem_altsOver (A := A) (l := [e]) (by simpa using he) (by simp)
  simpa [altOf] using this

theorem altsOver_mono {A B : List Re} (hs : ∀ y ∈ A, y ∈ B) (hl : A.length ≤ B.length) {t : Re}
    (ht : t ∈ altsOver A) : t ∈ altsOver B := by
  unfold altsOver at *
  obtain ⟨l, hl', rfl⟩ := List.mem_map.mp ht
  obtain ⟨h1, h2⟩ := (mem_wordsUpTo A _ l).mp hl'
  exact List.mem_map.mpr ⟨l, (mem_wordsUpTo B _ l).mpr ⟨fun y hy => hs y (h1 y hy), by omega⟩, rfl⟩

/-! ## Alternative lists -/

theorem altList_altOf : ∀ (l : List Re) (y : Re), y ∈ (altOf l).altList →
    y = .none ∨ ∃ z ∈ l, y ∈ z.altList
  | [], y, h => by simp [altOf, Re.altList] at h; exact Or.inl h
  | [r], y, h => Or.inr ⟨r, by simp, by simpa [altOf] using h⟩
  | r :: s :: rs, y, h => by
    have h' : y ∈ r.altList ++ (altOf (s :: rs)).altList := h
    rcases List.mem_append.mp h' with h1 | h1
    · exact Or.inr ⟨r, by simp, h1⟩
    · rcases altList_altOf (s :: rs) y h1 with h2 | ⟨z, hz, h2⟩
      · exact Or.inl h2
      · exact Or.inr ⟨z, List.mem_cons_of_mem _ hz, h2⟩

theorem mkSeq_cases (m b : Re) :
    mkSeq m b = .none ∨ (m = .eps ∧ mkSeq m b = b) ∨ mkSeq m b = .seq m b := by
  unfold mkSeq
  split
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  · exact Or.inr (Or.inr rfl)

/-! ## Closed sets of states -/

/-- The shape of a state set `X ++ altsOver A`: `none` is an atom, and every alternative of an
atom or of an extra state is an atom. -/
structure Shape (A X : List Re) : Prop where
  none_mem : Re.none ∈ A
  atoms_alt : ∀ e ∈ A, ∀ y ∈ e.altList, y ∈ A
  extras_alt : ∀ t ∈ X, ∀ y ∈ t.altList, y ∈ A

/-- Every state's alternatives are atoms. -/
theorem Shape.states_alt {A X : List Re} (h : Shape A X) :
    ∀ t ∈ X ++ altsOver A, ∀ y ∈ t.altList, y ∈ A := by
  intro t ht y hy
  rcases List.mem_append.mp ht with ht | ht
  · exact h.extras_alt t ht y hy
  · unfold altsOver at ht
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp ht
    obtain ⟨h1, _⟩ := (mem_wordsUpTo A _ l).mp hl
    rcases altList_altOf l y hy with rfl | ⟨z, hz, hy'⟩
    · exact h.none_mem
    · exact h.atoms_alt z (h1 z hz) y hy'

/-- `mkAlt` of two states is a state: it is one of them, or an alternation of distinct atoms. -/
theorem mkAlt_mem {A X : List Re} (h : Shape A X) {m n : Re}
    (hm : m ∈ X ++ altsOver A) (hn : n ∈ X ++ altsOver A) : mkAlt m n ∈ X ++ altsOver A := by
  unfold mkAlt
  split
  · exact hn
  · exact hm
  · apply List.mem_append_right
    apply altOf_mem_altsOver _ (nodup_eraseDups _)
    intro y hy
    rw [List.mem_eraseDups, mem_sortByKey, List.mem_append] at hy
    rcases hy with hy | hy
    · exact h.states_alt _ hm y hy
    · exact h.states_alt _ hn y hy

/-- A closed state set: the derivative of every atom is a state. -/
structure Closed (A X : List Re) : Prop extends Shape A X where
  atoms_deriv : ∀ e ∈ A, ∀ x, e.deriv x ∈ X ++ altsOver A

/-- The derivative of any term whose alternatives are atoms is a state. -/
theorem deriv_mem_of_atoms {A X : List Re} (h : Closed A X) (x : UInt8) :
    ∀ t : Re, (∀ y ∈ t.altList, y ∈ A) → t.deriv x ∈ X ++ altsOver A
  | .alt a b, ht => by
    have ha := deriv_mem_of_atoms h x a (fun y hy => ht y (by simp [Re.altList, hy]))
    have hb := deriv_mem_of_atoms h x b (fun y hy => ht y (by simp [Re.altList, hy]))
    exact mkAlt_mem h.toShape ha hb
  | .none, ht => h.atoms_deriv _ (ht _ (by simp [Re.altList])) x
  | .eps, ht => h.atoms_deriv _ (ht _ (by simp [Re.altList])) x
  | .cls _, ht => h.atoms_deriv _ (ht _ (by simp [Re.altList])) x
  | .seq _ _, ht => h.atoms_deriv _ (ht _ (by simp [Re.altList])) x
  | .star _, ht => h.atoms_deriv _ (ht _ (by simp [Re.altList])) x

/-- From a term whose alternatives are atoms, every input leads to it or to a state. -/
theorem derivs_mem_of_closed {A X : List Re} (h : Closed A X) :
    ∀ (w : Bytes) (r : Re), (∀ y ∈ r.altList, y ∈ A) → r.derivs w ∈ r :: (X ++ altsOver A)
  | [], r, _ => by simp [Re.derivs]
  | x :: w, r, hr => by
    have h1 := deriv_mem_of_atoms h x r hr
    have h2 := derivs_mem_of_closed h w (r.deriv x) (h.toShape.states_alt _ h1)
    simp only [Re.derivs]
    rcases List.mem_cons.mp h2 with e | e
    · rw [e]; exact List.mem_cons_of_mem _ h1
    · exact List.mem_cons_of_mem _ e

/-! ## Every regex has a closed state set -/

/-- The invariant, by structural induction: `r.parts` is closed and `r`'s alternatives are atoms. -/
structure PartsOk (r : Re) : Prop where
  closed : Closed r.parts.1 r.parts.2
  self_alt : ∀ y ∈ r.altList, y ∈ r.parts.1

theorem PartsOk.later_deriv {r : Re} (h : PartsOk r) :
    ∀ t ∈ r :: r.later, ∀ x, t.deriv x ∈ r.later := by
  intro t ht x
  unfold Re.later at *
  rcases List.mem_cons.mp ht with rfl | ht
  · exact deriv_mem_of_atoms h.closed x t h.self_alt
  · exact deriv_mem_of_atoms h.closed x t (h.closed.toShape.states_alt t ht)

theorem atom_mem_later {A X : List Re} {e : Re} (he : e ∈ A) : e ∈ X ++ altsOver A :=
  List.mem_append_right _ (atom_mem_altsOver he)

theorem partsOk : ∀ r : Re, PartsOk r
  | .none => {
      closed := {
        none_mem := by simp [Re.parts]
        atoms_alt := by intro e he y hy; simp [Re.parts] at he; subst he; simpa [Re.altList, Re.parts] using hy
        extras_alt := by intro t ht; simp [Re.parts] at ht
        atoms_deriv := by
          intro e he x; simp [Re.parts] at he; subst he
          exact atom_mem_later (by simp [Re.deriv, Re.parts]) }
      self_alt := by intro y hy; simpa [Re.altList, Re.parts] using hy }
  | .eps => {
      closed := {
        none_mem := by simp [Re.parts]
        atoms_alt := by
          intro e he y hy; simp [Re.parts] at he
          rcases he with rfl | rfl <;>
            (simp only [Re.altList, List.mem_singleton] at hy; subst hy; simp [Re.parts])
        extras_alt := by intro t ht; simp [Re.parts] at ht
        atoms_deriv := by
          intro e he x; simp [Re.parts] at he
          rcases he with rfl | rfl <;> exact atom_mem_later (by simp [Re.deriv, Re.parts]) }
      self_alt := by
        intro y hy; simp only [Re.altList, List.mem_singleton] at hy; subst hy; simp [Re.parts] }
  | .cls c => {
      closed := {
        none_mem := by simp [Re.parts]
        atoms_alt := by
          intro e he y hy; simp [Re.parts] at he
          rcases he with rfl | rfl | rfl <;>
            (simp only [Re.altList, List.mem_singleton] at hy; subst hy; simp [Re.parts])
        extras_alt := by intro t ht; simp [Re.parts] at ht
        atoms_deriv := by
          intro e he x; simp [Re.parts] at he
          rcases he with rfl | rfl | rfl
          · simp only [Re.deriv]
            split <;> exact atom_mem_later (by simp [Re.parts])
          · exact atom_mem_later (by simp [Re.deriv, Re.parts])
          · exact atom_mem_later (by simp [Re.deriv, Re.parts]) }
      self_alt := by
        intro y hy; simp only [Re.altList, List.mem_singleton] at hy; subst hy; simp [Re.parts] }
  | .alt a b => by
    have ia := partsOk a
    have ib := partsOk b
    have hlen1 : a.parts.1.length ≤ (a.parts.1 ++ b.parts.1).length := by simp
    have hlen2 : b.parts.1.length ≤ (a.parts.1 ++ b.parts.1).length := by simp
    refine {
      closed := {
        none_mem := by simp [Re.parts, ia.closed.none_mem]
        atoms_alt := ?_
        extras_alt := ?_
        atoms_deriv := ?_ }
      self_alt := ?_ }
    · intro e he y hy
      simp only [Re.parts, List.mem_append] at he ⊢
      rcases he with he | he
      · exact Or.inl (ia.closed.atoms_alt e he y hy)
      · exact Or.inr (ib.closed.atoms_alt e he y hy)
    · intro t ht y hy
      simp only [Re.parts, List.mem_append] at ht ⊢
      rcases ht with ht | ht
      · exact Or.inl (ia.closed.extras_alt t ht y hy)
      · exact Or.inr (ib.closed.extras_alt t ht y hy)
    · intro e he x
      simp only [Re.parts, List.mem_append] at he ⊢
      rcases he with he | he
      · rcases List.mem_append.mp (ia.closed.atoms_deriv e he x) with h1 | h1
        · exact Or.inl (Or.inl h1)
        · exact Or.inr (altsOver_mono (fun y hy => List.mem_append_left _ hy) hlen1 h1)
      · rcases List.mem_append.mp (ib.closed.atoms_deriv e he x) with h1 | h1
        · exact Or.inl (Or.inr h1)
        · exact Or.inr (altsOver_mono (fun y hy => List.mem_append_right _ hy) hlen2 h1)
    · intro y hy
      simp only [Re.altList, Re.parts, List.mem_append] at hy ⊢
      rcases hy with hy | hy
      · exact Or.inl (ia.self_alt y hy)
      · exact Or.inr (ib.self_alt y hy)
  | .seq a b => by
    have ia := partsOk a
    have ib := partsOk b
    -- abbreviations
    generalize hA : (Re.seq a b).parts.1 = A
    generalize hX : (Re.seq a b).parts.2 = X
    have hAdef : A = .seq a b :: .none :: (a.later.map fun d => .seq d b) ++ b.parts.1 := by
      rw [← hA]; rfl
    have hXdef : X = b :: b.parts.2 := by rw [← hX]; rfl
    have hbA : ∀ y ∈ b.parts.1, y ∈ A := by
      intro y hy; rw [hAdef]; simp [hy]
    have hseqA : ∀ d ∈ a.later, Re.seq d b ∈ A := by
      intro d hd; rw [hAdef]
      exact List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hd)))
    have hnoneA : Re.none ∈ A := by rw [hAdef]; simp
    have hlen : b.parts.1.length ≤ A.length := by rw [hAdef]; simp; omega
    have hbT : ∀ t ∈ b.later, t ∈ X ++ altsOver A := by
      intro t ht
      unfold Re.later at ht
      rcases List.mem_append.mp ht with ht | ht
      · rw [hXdef]; exact List.mem_append_left _ (List.mem_cons_of_mem _ ht)
      · exact List.mem_append_right _ (altsOver_mono hbA hlen ht)
    have hshape : Shape A X := {
      none_mem := hnoneA
      atoms_alt := by
        intro e he y hy
        rw [hAdef] at he
        simp only [List.mem_cons, List.mem_append, List.mem_map] at he
        rcases he with (rfl | rfl | ⟨d, hd, rfl⟩) | he
        · simp only [Re.altList, List.mem_singleton] at hy; subst hy; rw [hAdef]; simp
        · simp only [Re.altList, List.mem_singleton] at hy; subst hy; exact hnoneA
        · simp only [Re.altList, List.mem_singleton] at hy; subst hy; exact hseqA d hd
        · exact hbA y (ib.closed.atoms_alt e he y hy)
      extras_alt := by
        intro t ht y hy
        rw [hXdef] at ht
        rcases List.mem_cons.mp ht with rfl | ht
        · exact hbA y (ib.self_alt y hy)
        · exact hbA y (ib.closed.extras_alt t ht y hy) }
    -- the derivative of `seq d b` for `d = a` or a later state of `a`
    have key : ∀ d ∈ a :: a.later, ∀ x, (Re.seq d b).deriv x ∈ X ++ altsOver A := by
      intro d hd x
      have hd' := ia.later_deriv d hd x
      have hs : mkSeq (d.deriv x) b ∈ X ++ altsOver A := by
        rcases mkSeq_cases (d.deriv x) b with e | ⟨_, e⟩ | e
        · rw [e]; exact atom_mem_later hnoneA
        · rw [e, hXdef]; simp
        · rw [e]; exact atom_mem_later (hseqA _ hd')
      have hb : b.deriv x ∈ X ++ altsOver A := hbT _ (ib.later_deriv b (by simp) x)
      simp only [Re.deriv]
      split
      · exact mkAlt_mem hshape hs hb
      · exact hs
    refine {
      closed := { toShape := by rw [hA, hX]; exact hshape, atoms_deriv := ?_ }
      self_alt := ?_ }
    · rw [hA, hX]
      intro e he x
      rw [hAdef] at he
      simp only [List.mem_cons, List.mem_append, List.mem_map] at he
      rcases he with (rfl | rfl | ⟨d, hd, rfl⟩) | he
      · exact key a (by simp) x
      · exact atom_mem_later hnoneA
      · exact key d (List.mem_cons_of_mem _ hd) x
      · exact hbT _ (by unfold Re.later; exact ib.closed.atoms_deriv e he x)
    · intro y hy
      simp [Re.altList] at hy; subst hy
      rw [hA, hAdef]; simp
  | .star a => by
    have ia := partsOk a
    generalize hA : (Re.star a).parts.1 = A
    generalize hX : (Re.star a).parts.2 = X
    have hAdef : A = .star a :: .none :: a.later.map fun d => .seq d (.star a) := by
      rw [← hA]; rfl
    have hXdef : X = [] := by rw [← hX]; rfl
    have hseqA : ∀ d ∈ a.later, Re.seq d (.star a) ∈ A := by
      intro d hd; rw [hAdef]
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hd))
    have hnoneA : Re.none ∈ A := by rw [hAdef]; simp
    have hstarA : Re.star a ∈ A := by rw [hAdef]; simp
    have hshape : Shape A X := {
      none_mem := hnoneA
      atoms_alt := by
        intro e he y hy
        have : e.altList = [e] := by
          rw [hAdef] at he
          simp only [List.mem_cons, List.mem_map] at he
          rcases he with rfl | rfl | ⟨d, _, rfl⟩ <;> rfl
        rw [this, List.mem_singleton] at hy; subst hy; exact he
      extras_alt := by intro t ht; rw [hXdef] at ht; simp at ht }
    have hmk : ∀ d ∈ a.later, ∀ x, mkSeq (d.deriv x) (.star a) ∈ A := by
      intro d hd x
      rcases mkSeq_cases (d.deriv x) (.star a) with e | ⟨_, e⟩ | e
      · rw [e]; exact hnoneA
      · rw [e]; exact hstarA
      · rw [e]; exact hseqA _ (ia.later_deriv d (List.mem_cons_of_mem _ hd) x)
    have hstar : ∀ x, (Re.star a).deriv x ∈ A := by
      intro x
      simp only [Re.deriv]
      rcases mkSeq_cases (a.deriv x) (.star a) with e | ⟨_, e⟩ | e
      · rw [e]; exact hnoneA
      · rw [e]; exact hstarA
      · rw [e]; exact hseqA _ (ia.later_deriv a (by simp) x)
    refine {
      closed := { toShape := by rw [hA, hX]; exact hshape, atoms_deriv := ?_ }
      self_alt := ?_ }
    · rw [hA, hX]
      intro e he x
      rw [hAdef] at he
      simp only [List.mem_cons, List.mem_map] at he
      rcases he with rfl | rfl | ⟨d, hd, rfl⟩
      · exact atom_mem_later (hstar x)
      · exact atom_mem_later hnoneA
      · simp only [Re.deriv]
        split
        · exact mkAlt_mem hshape (atom_mem_later (hmk d hd x)) (atom_mem_later (hstar x))
        · exact atom_mem_later (hmk d hd x)
    · intro y hy
      simp [Re.altList] at hy; subst hy
      rw [hA]; exact hstarA

/-! ## The results -/

/-- **The matcher holds one of finitely many states.** After any input `w`, the matcher's state
`r.derivs w` is one of the explicit list `r.derivStates`. -/
theorem derivs_mem_derivStates (r : Re) (w : Bytes) : r.derivs w ∈ r.derivStates := by
  have h := partsOk r
  exact derivs_mem_of_closed h.closed w r h.self_alt

/-- Matching is the derivative by the input, then `nullable`. -/
theorem matchB_eq_derivs : ∀ (r : Re) (w : Bytes), r.matchB w = (r.derivs w).nullable
  | _, [] => rfl
  | r, x :: w => matchB_eq_derivs (r.deriv x) w

/-- Matching a word that starts with `w` continues from the state after `w`. -/
theorem matchB_append : ∀ (r : Re) (w s : Bytes), r.matchB (w ++ s) = (r.derivs w).matchB s
  | _, [], _ => rfl
  | r, x :: w, s => matchB_append (r.deriv x) w s

theorem size_le_foldr_max : ∀ (L : List Re) (t : Re), t ∈ L → t.size ≤ (L.map Re.size).foldr max 0
  | [], _, h => by simp at h
  | u :: us, t, h => by
    simp only [List.map_cons, List.foldr_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (size_le_foldr_max us t h) (Nat.le_max_right _ _)

/-- **The state's size is bounded by a constant of the pattern**, whatever the input. -/
theorem derivs_size (r : Re) (w : Bytes) : (r.derivs w).size ≤ r.stateBound :=
  size_le_foldr_max _ _ (derivs_mem_derivStates r w)

/-- **The work of each matching step is bounded by a constant of the pattern**: the next state is
at most `2 · stateBound²` nodes, whatever was read before. -/
theorem derivs_deriv_size (r : Re) (w : Bytes) (x : UInt8) :
    ((r.derivs w).deriv x).size ≤ 2 * r.stateBound * r.stateBound := by
  have h1 := deriv_size x (r.derivs w)
  have h2 := derivs_size r w
  have h3 : 2 * (r.derivs w).size * (r.derivs w).size ≤ 2 * r.stateBound * r.stateBound :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_refl 2) h2) h2
  omega

/-- If `r` matches some word, `r.maybeNonEmpty` says so (it is `false` only for the empty language). -/
theorem maybeNonEmpty_of_matches {r : Re} {w : Bytes} (h : Matches r w) : r.maybeNonEmpty = true := by
  induction h with
  | eps => rfl
  | cls _ => rfl
  | seq _ _ iha ihb => simp [Re.maybeNonEmpty, iha, ihb]
  | altL _ ih => simp [Re.maybeNonEmpty, ih]
  | altR _ ih => simp [Re.maybeNonEmpty, ih]
  | starNil => rfl
  | starCons _ _ _ _ => rfl

/-- A regex that matches some URI starting with `pfx` passes the `-t` test `maybeNonEmpty` after
`pfx`. -/
theorem maybeNonEmpty_derivs_of_match (re : Re) (pfx s : Bytes) (h : regexMatches re (pfx ++ s) = true) :
    (re.derivs pfx).maybeNonEmpty = true := by
  unfold regexMatches at h
  rw [matchB_append] at h
  exact maybeNonEmpty_of_matches ((matchB_iff _ _).mp h)

end LeanNginx.Proofs
