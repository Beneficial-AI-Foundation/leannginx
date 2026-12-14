import LeanNginx.Proofs.RegexCapSpec
import LeanNginx.Proofs.RegexSyntax
/-!
The capture parser erases to the location parser (`parseT_erase`), so a capture program matches
exactly what the location regex matches (`capMatch_isSome_iff`).
-/

set_option linter.unusedSimpArgs false

namespace LeanNginx.Proofs
open LeanNginx

theorem erase_ofRe : ∀ r : Re, (TRe.ofRe r).erase = r
  | .none => rfl
  | .eps => rfl
  | .cls _ => rfl
  | .seq a b => by simp [TRe.ofRe, TRe.erase, erase_ofRe a, erase_ofRe b]
  | .alt a b => by simp [TRe.ofRe, TRe.erase, erase_ofRe a, erase_ofRe b]
  | .star a => by simp [TRe.ofRe, TRe.erase, erase_ofRe a]

theorem erase_repeatT (a : TRe) : ∀ n, (repeatT a n).erase = repeatRe a.erase n
  | 0 => rfl
  | n + 1 => by simp [repeatT, repeatRe, TRe.erase, erase_repeatT a n]

theorem erase_optT (a : TRe) (g : Bool) : ∀ k, (boundedT.optT a g k).erase = boundedRe.optRe a.erase k
  | 0 => rfl
  | k + 1 => by simp [boundedT.optT, boundedRe.optRe, TRe.erase, erase_optT a g k]

theorem erase_boundedT (a : TRe) (n : Nat) (g : Bool) (m : Option Nat) :
    (boundedT a n g m).erase = boundedRe a.erase n m := by
  cases m <;> simp [boundedT, boundedRe, TRe.erase, erase_repeatT, erase_optT]

theorem quantMode_ok (s : Bytes) (g : Bool) (r : Bytes) (h : quantMode s = .ok (g, r)) :
    r = parseQuant.skipLazy s := by
  unfold quantMode at h
  split at h
  · cases h; rfl
  · cases h
  · cases h
    rename_i r' h1 h2
    unfold parseQuant.skipLazy
    split
    · rename_i r0; exact absurd rfl (h1 r0)
    · rename_i r0; exact absurd rfl (h2 r0)
    · rfl

theorem parseQuantT_erase (a : TRe) (s : Bytes) (t : TRe) (r : Bytes) (h : parseQuantT a s = .ok (t, r)) :
    parseQuant a.erase s = .ok (t.erase, r) := by
  unfold parseQuantT at h
  split at h
  · split at h
    · rename_i g r0 hq; cases h; simp [parseQuant, ← quantMode_ok _ _ _ hq, TRe.erase]
    · cases h
  · split at h
    · rename_i g r0 hq; cases h; simp [parseQuant, ← quantMode_ok _ _ _ hq, TRe.erase]
    · cases h
  · split at h
    · rename_i g r0 hq; cases h; simp [parseQuant, ← quantMode_ok _ _ _ hq, TRe.erase]
    · cases h
  · rename_i rest
    split at h
    · cases h
    · rename_i n m r1 hb
      split at h
      · cases h
      · rename_i h1
        split at h
        · cases h
        · rename_i h2
          split at h
          · rename_i g r2 hq
            cases h
            simp only [parseQuant, hb, h1, h2, if_false, Bool.false_eq_true, ↓reduceIte,
              ← quantMode_ok _ _ _ hq, erase_boundedT]
          · cases h
    · cases h; simp only [parseQuant, ‹parseBraces rest = .ok none›]
  · cases h
    rename_i h1 h2 h3 h4
    unfold parseQuant
    split
    · rename_i r0; exact absurd rfl (h1 r0)
    · rename_i r0; exact absurd rfl (h2 r0)
    · rename_i r0; exact absurd rfl (h3 r0)
    · rename_i r0; exact absurd rfl (h4 r0)
    · rfl

theorem groupKind_atom (ci : Bool) (fuel : Nat) (rest r0 : Bytes) (cap : Bool) (a : Re) (r'' : Bytes)
    (h : groupKind rest = .ok (r0, cap)) (hp : parseAlt ci fuel r0 = .ok (a, 41 :: r'')) :
    parseAtom ci (fuel + 1) (40 :: rest) = .ok (a, r'') := by
  unfold groupKind at h
  split at h
  · cases h; simp only [parseAtom, beq_self_eq_true, ↓reduceIte, bind, Except.bind, hp]; rfl
  · cases h
  · cases h
    simp only [parseAtom, beq_self_eq_true, ↓reduceIte, bind, Except.bind]
    split <;> (try simp_all) <;> rfl

/-- **The capture parser builds what the location parser builds**, with groups and laziness
added. -/
theorem parseT_erase (ci : Bool) : ∀ fuel : Nat,
    (∀ s n t r n', parseAltT ci fuel s n = .ok (t, r, n') → parseAlt ci fuel s = .ok (t.erase, r)) ∧
    (∀ s acc n t r n', parseSeqT ci fuel s acc n = .ok (t, r, n') →
      parseSeq ci fuel s acc.erase = .ok (t.erase, r)) ∧
    (∀ s n t r n', parseAtomT ci fuel s n = .ok (t, r, n') → parseAtom ci fuel s = .ok (t.erase, r)) := by
  intro fuel
  induction fuel with
  | zero =>
    refine ⟨fun s n t r n' h => ?_, fun s acc n t r n' h => ?_, fun s n t r n' h => ?_⟩
    · simp [parseAltT] at h
    · simp [parseSeqT] at h
    · simp [parseAtomT] at h
  | succ fuel ih =>
    obtain ⟨ihA, ihS, ihT⟩ := ih
    refine ⟨fun s n t r n' h => ?_, fun s acc n t r n' h => ?_, fun s n t r n' h => ?_⟩
    · -- alternation
      simp only [parseAltT] at h
      cases hs : parseSeqT ci fuel s .eps n with
      | error e => simp [hs] at h
      | ok v =>
        obtain ⟨a, r1, n1⟩ := v
        simp only [hs] at h
        have hp := ihS s .eps n a r1 n1 hs
        simp only [TRe.erase] at hp
        simp only [parseAlt, hp, bind, Except.bind]
        cases r1 with
        | nil => cases h; rfl
        | cons y r' =>
          by_cases hy : y = 124
          · subst hy
            simp only at h
            cases ha : parseAltT ci fuel r' n1 with
            | error e => simp [ha] at h
            | ok v2 =>
              obtain ⟨b, r2, n2⟩ := v2
              simp only [ha, Except.ok.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl, rfl⟩ := h
              simp only [ihA r' n1 b r2 n2 ha, pure, Except.pure, TRe.erase]
          · split at h
            · simp_all
            · cases h
              split
              · simp_all
              · rfl
    · -- sequence
      cases s with
      | nil => simp only [parseSeqT] at h; cases h; simp [parseSeq, pure, Except.pure]
      | cons c rest =>
        simp only [parseSeqT] at h
        split at h
        · rename_i hc; cases h; simp [parseSeq, hc, pure, Except.pure]
        · rename_i hc
          split at h
          · cases h
          · rename_i atom r1 n1 hat
            split at h
            · cases h
            · rename_i q r2 hq
              have h1 := ihT (c :: rest) n atom r1 n1 hat
              have h2 := parseQuantT_erase atom r1 q r2 hq
              have h3 := ihS r2 _ n1 t r n' h
              simp only [parseSeq, hc, h1, h2, bind, Except.bind, if_false, Bool.false_eq_true]
              rw [← h3]
              congr 1
              by_cases he : acc.erase = .eps
              · simp [he]
              · simp [he, TRe.erase]
    · -- atom
      cases s with
      | nil => simp [parseAtomT] at h
      | cons c rest =>
        by_cases hc : c = 40
        · subst hc
          simp only [parseAtomT, beq_self_eq_true, ↓reduceIte] at h
          cases hg : groupKind rest with
          | error e => simp [hg] at h
          | ok v =>
            obtain ⟨r0, cap⟩ := v
            simp only [hg] at h
            cases ha : parseAltT ci fuel r0 (if cap then n + 1 else n) with
            | error e => simp [ha] at h
            | ok v2 =>
              obtain ⟨a, r1, n1⟩ := v2
              simp only [ha] at h
              have hp := ihA r0 _ a r1 n1 ha
              cases r1 with
              | nil => simp at h
              | cons y r2 =>
                by_cases hy : y = 41
                · subst hy
                  rw [groupKind_atom ci fuel rest r0 cap a.erase r2 hg hp]
                  cases cap
                  · simp at h; obtain ⟨rfl, rfl, rfl⟩ := h; rfl
                  · by_cases he : (a.erase == .eps) = true
                    · simp [he] at h
                    · simp [he] at h; obtain ⟨rfl, rfl, rfl⟩ := h; rfl
                · split at h <;> simp_all
        · have hc' : (c == 40) = false := by simpa using hc
          simp only [parseAtomT, hc', Bool.false_eq_true, if_false] at h
          split at h
          · rename_i r0 rest' hpa
            cases h
            rw [hpa, erase_ofRe]
          · cases h

/-! ## Whole patterns -/

/-- An alternative of a capture program matches `s` in the language semantics: its body's
erasure matches a middle part, with what its anchors allow around it. -/
def AltM (a : CapAlt) (s : Bytes) : Prop :=
  ∃ pre mid post, s = pre ++ mid ++ post ∧ Matches a.body.erase mid ∧
    (a.anch = true → pre = []) ∧ (a.dollar = true → post = [] ∨ post = [10])

theorem compileCapAlt_spec (ci : Bool) (q : Bytes) (k : Nat) (a : CapAlt) (k' : Nat)
    (h : compileCapAlt ci q k = .ok (a, k')) :
    (∃ r', compileAlt ci q = .ok r') ∧ ∀ r', compileAlt ci q = .ok r' → ∀ s, Matches r' s ↔ AltM a s := by
  simp only [compileCapAlt] at h
  split at h
  · cases h
  · rename_i t rest n1 hp
    split at h
    · rename_i hr
      cases h
      have hrest : rest = [] := List.isEmpty_iff.mp hr
      subst hrest
      have hpl := (parseT_erase ci _).1 _ _ _ _ _ hp
      refine ⟨?_, fun r' hr' s => ?_⟩
      · cases hc : compileAlt ci q with
        | ok r' => exact ⟨r', rfl⟩
        | error e => simp [compileAlt, hpl, bind, Except.bind, pure, Except.pure] at hc
      · obtain ⟨core, hcore, hspec⟩ := compileAlt_spec ci q r' hr'
        rw [hpl] at hcore
        cases hcore
        rw [hspec s]
        rfl
    · cases h

theorem compileCapAlts_spec (ci : Bool) : ∀ (qs : List Bytes) (n : Nat) (as : List CapAlt) (n' : Nat),
    compileCapAlts ci qs n = .ok (as, n') → ∀ s,
      (∃ q ∈ qs, ∃ r', compileAlt ci q = .ok r' ∧ Matches r' s) ↔ ∃ a ∈ as, AltM a s
  | [], n, as, n', h => by
    simp only [compileCapAlts, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    intro s; simp
  | q :: qs, n, as, n', h => by
    simp only [compileCapAlts] at h
    cases ha : compileCapAlt ci q n with
    | error e => simp [ha] at h
    | ok v =>
      obtain ⟨a, n1⟩ := v
      simp only [ha] at h
      cases has : compileCapAlts ci qs n1 with
      | error e => simp [has] at h
      | ok v2 =>
        obtain ⟨as', n2⟩ := v2
        simp only [has, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        intro s
        obtain ⟨⟨r0, hr0⟩, hsp⟩ := compileCapAlt_spec ci q n a n1 ha
        have ih := compileCapAlts_spec ci qs n1 as' n2 has s
        constructor
        · rintro ⟨q', hq', r', hr', hm⟩
          rcases List.mem_cons.mp hq' with rfl | hq'
          · exact ⟨a, List.mem_cons_self, (hsp r' hr' s).mp hm⟩
          · obtain ⟨a', ha', hm'⟩ := ih.mp ⟨q', hq', r', hr', hm⟩
            exact ⟨a', List.mem_cons_of_mem _ ha', hm'⟩
        · rintro ⟨a', ha', hm⟩
          rcases List.mem_cons.mp ha' with rfl | ha'
          · exact ⟨q, List.mem_cons_self, r0, hr0, (hsp r0 hr0 s).mpr hm⟩
          · obtain ⟨q', hq', r', hr', hm'⟩ := ih.mpr ⟨a', ha', hm⟩
            exact ⟨q', List.mem_cons_of_mem _ hq', r', hr', hm'⟩

theorem compileCap_spec (ci : Bool) (p : Bytes) (re : Re) (P : CapProg)
    (hr : compileRegex ci p = .ok re) (hP : compileCap ci p = .ok P) (s : Bytes) :
    Matches re s ↔ ∃ a ∈ P.alts, AltM a s := by
  unfold compileCap at hP
  split at hP
  · cases hP
  · rename_i alts n halts
    cases hP
    rw [compileRegex_alts ci p re hr s]
    exact compileCapAlts_spec ci _ _ _ _ halts s

/-- PCRE's search finds a match exactly when some alternative matches in the language
semantics. -/
theorem pcreMatches_ne_nil_iff (P : CapProg) (w : Bytes) :
    (∃ c, c ∈ pcreMatches P w) ↔ ∃ a ∈ P.alts, AltM a w := by
  constructor
  · rintro ⟨c, hc⟩
    simp only [pcreMatches, pcreAt, List.mem_flatMap, List.mem_range, List.mem_filter] at hc
    obtain ⟨i, hi, a, ⟨ha, hanch⟩, e, he, hce⟩ := hc
    split at hce
    · rename_i hend
      obtain ⟨m, hm, hmm⟩ := parses_sound _ _ _ _ e he
      refine ⟨a, ha, w.take i, m, e.2.2, ?_, hmm, fun h => ?_, fun h => ?_⟩
      · rw [List.append_assoc, ← hm, List.take_append_drop]
      · simp [h] at hanch; subst hanch; simp
      · simp only [endOk, h, Bool.not_true, Bool.false_or, Bool.or_eq_true, List.isEmpty_iff,
          beq_iff_eq] at hend
        exact hend
    · simp at hce
  · rintro ⟨a, ha, pre, mid, post, rfl, hm, hpre, hpost⟩
    obtain ⟨e, he, hrest⟩ := parses_complete (TRe.group 0 a.body) mid hm (capsInit P) pre.length post
    refine ⟨e.1, ?_⟩
    simp only [pcreMatches, pcreAt, List.mem_flatMap, List.mem_range, List.mem_filter]
    refine ⟨pre.length, by simp; omega, a, ⟨ha, ?_⟩, e, ?_, ?_⟩
    · cases hanch : a.anch
      · simp
      · simp [hpre hanch]
    · rw [List.append_assoc, List.drop_left]; exact he
    · rw [hrest]
      have : endOk a.dollar post = true := by
        cases hd : a.dollar
        · simp [endOk]
        · rcases hpost hd with rfl | rfl <;> simp [endOk]
      simp [this]

/-- **The capture machine finds a match exactly when the location's regex matches** (the
matcher `regexMatches` on the regex `compileRegex` built from the same pattern). -/
theorem capMatch_isSome_iff (ci : Bool) (p : Bytes) (re : Re) (P : CapProg)
    (hr : compileRegex ci p = .ok re) (hP : compileCap ci p = .ok P) (w : Bytes) :
    (capMatch P w).isSome = regexMatches re w := by
  have h1 : (capMatch P w).isSome = true ↔ ∃ c, c ∈ pcreMatches P w := by
    rw [capMatch_eq_pcreFirst, pcreFirst]
    cases pcreMatches P w with
    | nil => simp
    | cons x xs => simp
  have h2 : regexMatches re w = true ↔ ∃ c, c ∈ pcreMatches P w := by
    rw [regexMatches, matchB_iff, compileCap_spec ci p re P hr hP, pcreMatches_ne_nil_iff]
  cases h : (capMatch P w).isSome <;> cases h' : regexMatches re w <;> simp_all

end LeanNginx.Proofs
