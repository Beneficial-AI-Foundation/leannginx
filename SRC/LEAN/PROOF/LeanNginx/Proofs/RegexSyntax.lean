import PROOF.LeanNginx.Proofs.Regex
/-! The translation from nginx/PCRE regex syntax to `Re`: anchors, alternation, literals,
counted repetition, classes, escapes, and the size cap. -/

set_option linter.unusedSimpArgs false

namespace LeanNginx.Proofs
open LeanNginx

/-! ## Building blocks -/

theorem star_any : ∀ w : Bytes, Matches (.star anyByte) w
  | [] => Matches.starNil
  | x :: t => by
    have h : Matches anyByte [x] := Matches.cls (by simp [anyByte, CClass.mem])
    simpa using Matches.starCons h (star_any t)

theorem dollar_iff (w : Bytes) : Matches dollarRe w ↔ w = [] ∨ w = [10] := by
  unfold dollarRe
  constructor
  · intro h
    rcases alt_inv h with h | h
    · exact Or.inl (eps_inv h)
    · obtain ⟨x, rfl, hx⟩ := cls_inv h
      right
      simp only [CClass.mem, rng, List.any_cons, List.any_nil, Bool.or_false, bne_iff_ne, ne_eq,
        Bool.and_eq_true, decide_eq_true_eq] at hx
      simp only [List.cons.injEq, and_true]
      have := hx; revert this
      simp only [Bool.not_eq_false]
      intro h'
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h'
      exact UInt8.le_antisymm h'.2 h'.1
  · rintro (rfl | rfl)
    · exact Matches.altL Matches.eps
    · exact Matches.altR (Matches.cls (by decide))

theorem seq_iff (a b : Re) (w : Bytes) : Matches (.seq a b) w ↔ ∃ s t, w = s ++ t ∧ Matches a s ∧ Matches b t :=
  ⟨seq_inv, fun ⟨_, _, hw, ha, hb⟩ => hw ▸ Matches.seq ha hb⟩

theorem alt_iff (a b : Re) (w : Bytes) : Matches (.alt a b) w ↔ Matches a w ∨ Matches b w :=
  ⟨alt_inv, fun h => h.elim Matches.altL Matches.altR⟩

/-! ## Anchors -/

theorem startWrap_iff (sa : Bool) (r : Re) (w : Bytes) :
    Matches (if sa then r else .seq (.star anyByte) r) w ↔
      ∃ pre mid, w = pre ++ mid ∧ Matches r mid ∧ (sa = true → pre = []) := by
  cases sa
  · simp only [Bool.false_eq_true, ↓reduceIte, seq_iff, false_implies, and_true]
    constructor
    · rintro ⟨s, t, rfl, _, ht⟩; exact ⟨s, t, rfl, ht⟩
    · rintro ⟨s, t, rfl, ht⟩; exact ⟨s, t, rfl, star_any s, ht⟩
  · simp only [↓reduceIte, forall_const]
    constructor
    · intro h; exact ⟨[], w, rfl, h, rfl⟩
    · rintro ⟨pre, mid, rfl, h, rfl⟩; simpa using h

theorem endWrap_iff (ea : Bool) (r : Re) (w : Bytes) :
    Matches (if ea then .seq r dollarRe else .seq r (.star anyByte)) w ↔
      ∃ mid post, w = mid ++ post ∧ Matches r mid ∧ (ea = true → post = [] ∨ post = [10]) := by
  cases ea
  · simp only [Bool.false_eq_true, ↓reduceIte, seq_iff, false_implies, and_true]
    constructor
    · rintro ⟨s, t, rfl, hs, _⟩; exact ⟨s, t, rfl, hs⟩
    · rintro ⟨s, t, rfl, hs⟩; exact ⟨s, t, rfl, hs, star_any t⟩
  · simp only [↓reduceIte, seq_iff, dollar_iff, forall_const]

/-- What `compileAlt` builds, unfolded: the body (the alternative without its anchors) parses
completely to some `core`, and the compiled alternative matches `pre ++ mid ++ post` where `core`
matches `mid`, `pre` is empty if the alternative starts with `^`, and `post` is empty or a single
newline if it ends with `$` (PCRE's `$`). -/
theorem compileAlt_spec (ci : Bool) (pat : Bytes) (r : Re) (h : compileAlt ci pat = .ok r) :
    ∃ core, parseAlt ci (4 * (altBody pat).length + 4) (altBody pat) = .ok (core, []) ∧
      ∀ s, Matches r s ↔ ∃ pre mid post, s = pre ++ mid ++ post ∧ Matches core mid ∧
        (startAnchored pat = true → pre = []) ∧ (endAnchored pat = true → post = [] ∨ post = [10]) := by
  unfold compileAlt at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  · rename_i v hp
    obtain ⟨core, rest⟩ := v
    simp only at h
    cases hr : rest.isEmpty
    · simp [hr, throw, throwThe, MonadExceptOf.throw, Except.bind] at h
    · simp only [hr, pure, Except.pure, Except.bind] at h
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at h
      have hrest : rest = [] := List.isEmpty_iff.mp hr
      subst hrest
      refine ⟨core, hp, fun s => ?_⟩
      rw [← h, endWrap_iff]
      constructor
      · rintro ⟨m, post, rfl, hm, hpost⟩
        rw [startWrap_iff] at hm
        obtain ⟨pre, mid, rfl, hc, hpre⟩ := hm
        exact ⟨pre, mid, post, rfl, hc, hpre, hpost⟩
      · rintro ⟨pre, mid, post, rfl, hc, hpre, hpost⟩
        exact ⟨pre ++ mid, post, rfl, (startWrap_iff _ _ _).mpr ⟨pre, mid, rfl, hc, hpre⟩, hpost⟩

/-- Without `^`, a match may start anywhere: what matches still matches with anything before it. -/
theorem compileAlt_unanchored_start (ci : Bool) (pat : Bytes) (r : Re) (h : compileAlt ci pat = .ok r)
    (hs : startAnchored pat = false) (s pre : Bytes) (hm : Matches r s) : Matches r (pre ++ s) := by
  obtain ⟨core, _, hc⟩ := compileAlt_spec ci pat r h
  obtain ⟨p, m, q, rfl, hm, _, hq⟩ := (hc s).mp hm
  exact (hc _).mpr ⟨pre ++ p, m, q, by simp, hm, by simp [hs], hq⟩

/-- Without `$`, a match may end anywhere: what matches still matches with anything after it. -/
theorem compileAlt_unanchored_end (ci : Bool) (pat : Bytes) (r : Re) (h : compileAlt ci pat = .ok r)
    (he : endAnchored pat = false) (s post : Bytes) (hm : Matches r s) : Matches r (s ++ post) := by
  obtain ⟨core, _, hc⟩ := compileAlt_spec ci pat r h
  obtain ⟨p, m, q, rfl, hm, hp, _⟩ := (hc s).mp hm
  exact (hc _).mpr ⟨p, m, q ++ post, by simp, hm, hp, by simp [he]⟩

/-! ## Alternation -/

theorem compileAlts_iff (ci : Bool) : ∀ (qs : List Bytes) (r : Re), qs ≠ [] →
    compileAlts ci qs = .ok r →
    ∀ s, Matches r s ↔ ∃ q ∈ qs, ∃ r', compileAlt ci q = .ok r' ∧ Matches r' s
  | [], _, hne, _ => absurd rfl hne
  | [q], r, _, h => by
    intro s
    simp only [compileAlts] at h
    simp only [List.mem_singleton, exists_eq_left, h, Except.ok.injEq, exists_eq_left']
  | q :: q2 :: qs, r, _, h => by
    intro s
    simp only [compileAlts, bind, Except.bind, pure, Except.pure] at h
    split at h
    · cases h
    · rename_i ra hra
      split at h
      · cases h
      · rename_i rb hrb
        cases h
        rw [alt_iff, compileAlts_iff ci (q2 :: qs) rb (by simp) hrb s]
        constructor
        · rintro (h | ⟨q', hq', r', hr', hm⟩)
          · exact ⟨q, List.mem_cons_self, ra, hra, h⟩
          · exact ⟨q', List.mem_cons_of_mem _ hq', r', hr', hm⟩
        · rintro ⟨q', hq', r', hr', hm⟩
          rcases List.mem_cons.mp hq' with rfl | hq'
          · rw [hra] at hr'; cases hr'; exact Or.inl hm
          · exact Or.inr ⟨q', hq', r', hr', hm⟩

theorem splitTopAlts_go_ne_nil (p : Bytes) (d : Nat) (cls st px : Bool) (cur : Bytes)
    (done : List Bytes) : splitTopAlts.go p d cls st px cur done ≠ [] := by
  fun_induction splitTopAlts.go p d cls st px cur done <;> simp_all

theorem splitTopAlts_ne_nil (p : Bytes) : splitTopAlts p ≠ [] := splitTopAlts_go_ne_nil _ _ _ _ _ _ _

theorem compileRegex_inner (ci : Bool) (p : Bytes) (r : Re) (h : compileRegex ci p = .ok r) :
    compileAlts ci (splitTopAlts p) = .ok r ∧ r.size ≤ maxReSize := by
  unfold compileRegex at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  · rename_i r' hr
    split at h
    · cases h
    · rename_i hs
      simp only [pure, Except.pure, Except.ok.injEq] at h
      subst h
      exact ⟨hr, Nat.le_of_not_lt hs⟩

/-- **Top-level alternation**: a compiled regex matches exactly what one of its top-level
alternatives (`splitTopAlts`), each compiled with its own anchors, matches. -/
theorem compileRegex_alts (ci : Bool) (p : Bytes) (r : Re) (h : compileRegex ci p = .ok r) (s : Bytes) :
    Matches r s ↔ ∃ q ∈ splitTopAlts p, ∃ r', compileAlt ci q = .ok r' ∧ Matches r' s :=
  compileAlts_iff ci _ r (splitTopAlts_ne_nil p) (compileRegex_inner ci p r h).1 s

/-- **Size cap**: every compiled regex has at most `maxReSize` nodes. -/
theorem compileRegex_size (ci : Bool) (p : Bytes) (r : Re) (h : compileRegex ci p = .ok r) :
    r.size ≤ maxReSize :=
  (compileRegex_inner ci p r h).2

/-! ## Escapes -/

/-- An escaped letter or digit PCRE gives a meaning we do not implement is an error in a regex
atom. -/
theorem parseAtom_unsupported_escape (ci : Bool) (n : Nat) (c : UInt8) (rest : Bytes)
    (hu : escUnsupported c = true) (hr : escRanges c = none) :
    ∃ e, parseAtom ci (n + 1) (92 :: c :: rest) = .error e := by
  simp only [parseAtom]
  by_cases hd : (isDigit c && c != 48) = true
  · simp [hd]
  · simp only [Bool.not_eq_true] at hd
    simp [hd, hr, hu]

/-- ... and inside `[...]`. -/
theorem parseClassBody_unsupported_escape (n : Nat) (first : Bool) (c : UInt8) (rest : Bytes)
    (acc : List (UInt8 × UInt8)) (hu : escUnsupported c = true) (hr : escRanges c = none) :
    ∃ e, parseClassBody (n + 1) first (92 :: c :: rest) acc = .error e := by
  simp [parseClassBody, classAtom, hr, hu]

end LeanNginx.Proofs
