import PROOF.LeanNginx.Proofs.RegexSyntax
/-! `~*`: a regex compiled case-insensitively cannot tell a URI from its lower-cased form. -/

set_option linter.unusedSimpArgs false

namespace LeanNginx.Proofs
open LeanNginx

/-! ## `foldRanges` makes a class closed under ASCII case -/

/-- The ranges `foldRanges` adds for one range: the other case of its letters. -/
def foldOne (r : UInt8 × UInt8) : List (UInt8 × UInt8) :=
  let (a, b) := r
  (if b < 65 || a > 90 then [] else [(max a 65 + 32, min b 90 + 32)]) ++
  (if b < 97 || a > 122 then [] else [(max a 97 - 32, min b 122 - 32)])

def inR (x : UInt8) (r : UInt8 × UInt8) : Bool := r.1 ≤ x && x ≤ r.2

theorem fold_point_nat (a b x : Nat) :
    ((a ≤ x ∧ x ≤ b) ∨
      (¬(b < 65 ∨ a > 90) ∧ max a 65 + 32 ≤ x ∧ x ≤ min b 90 + 32) ∨
      (¬(b < 97 ∨ a > 122) ∧ max a 97 - 32 ≤ x ∧ x ≤ min b 122 - 32)) ↔
    (let y := if 65 ≤ x ∧ x ≤ 90 then x + 32 else x
     (a ≤ y ∧ y ≤ b) ∨
      (¬(b < 65 ∨ a > 90) ∧ max a 65 + 32 ≤ y ∧ y ≤ min b 90 + 32) ∨
      (¬(b < 97 ∨ a > 122) ∧ max a 97 - 32 ≤ y ∧ y ≤ min b 122 - 32)) := by
  simp only
  split <;> omega

theorem inR_nat (x a b : UInt8) : inR x (a, b) = decide (a.toNat ≤ x.toNat ∧ x.toNat ≤ b.toNat) := by
  simp [inR, UInt8.le_iff_toNat_le]

theorem c_toNat (n : Nat) (h : n < 256) : (OfNat.ofNat n : UInt8).toNat = n := by
  simp only [UInt8.toNat_ofNat]; omega

theorem le_c (a : UInt8) (n : Nat) (h : n < 256) : (a ≤ (OfNat.ofNat n : UInt8)) ↔ a.toNat ≤ n := by
  rw [UInt8.le_iff_toNat_le, c_toNat n h]

theorem up_toNat (a b : UInt8) (h : (b < 65 || a > 90) = false) :
    (max a 65 + 32).toNat = max a.toNat 65 + 32 ∧ (min b 90 + 32).toNat = min b.toNat 90 + 32 := by
  have ha := a.toNat_lt; have hb := b.toNat_lt
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, UInt8.lt_iff_toNat_lt, gt_iff_lt,
    c_toNat 65 (by omega), c_toNat 90 (by omega)] at h
  have m1 : max a 65 = if a ≤ 65 then 65 else a := rfl
  have m3 : min b 90 = if b ≤ 90 then b else 90 := rfl
  rw [m1, m3]
  constructor
  · by_cases c : a ≤ 65
    · simp only [c, ↓reduceIte]
      have c' := (le_c a 65 (by omega)).mp c
      rw [show ((65 : UInt8) + 32).toNat = 97 by decide, Nat.max_def]; split <;> omega
    · simp only [c, ↓reduceIte]
      have c' : ¬ a.toNat ≤ 65 := fun h' => c ((le_c a 65 (by omega)).mpr h')
      rw [UInt8.toNat_add, c_toNat 32 (by omega), Nat.max_def]; split <;> omega
  · by_cases c : b ≤ 90
    · simp only [c, ↓reduceIte]
      have c' := (le_c b 90 (by omega)).mp c
      rw [UInt8.toNat_add, c_toNat 32 (by omega), Nat.min_def]; split <;> omega
    · simp only [c, ↓reduceIte]
      have c' : ¬ b.toNat ≤ 90 := fun h' => c ((le_c b 90 (by omega)).mpr h')
      rw [show ((90 : UInt8) + 32).toNat = 122 by decide, Nat.min_def]; split <;> omega

theorem lo_toNat (a b : UInt8) (h : (b < 97 || a > 122) = false) :
    (max a 97 - 32).toNat = max a.toNat 97 - 32 ∧ (min b 122 - 32).toNat = min b.toNat 122 - 32 := by
  have ha := a.toNat_lt; have hb := b.toNat_lt
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, UInt8.lt_iff_toNat_lt, gt_iff_lt,
    c_toNat 97 (by omega), c_toNat 122 (by omega)] at h
  have m2 : max a 97 = if a ≤ 97 then 97 else a := rfl
  have m4 : min b 122 = if b ≤ 122 then b else 122 := rfl
  have h32 : (32 : UInt8).toNat = 32 := rfl
  rw [m2, m4]
  constructor
  · by_cases c : a ≤ 97
    · simp only [c, ↓reduceIte]
      have c' := (le_c a 97 (by omega)).mp c
      rw [show ((97 : UInt8) - 32).toNat = 65 by decide, Nat.max_def]; split <;> omega
    · simp only [c, ↓reduceIte]
      have c' : ¬ a.toNat ≤ 97 := fun h' => c ((le_c a 97 (by omega)).mpr h')
      rw [UInt8.toNat_sub_of_le _ _ (by rw [UInt8.le_iff_toNat_le, h32]; omega), h32, Nat.max_def]
      split <;> omega
  · by_cases c : b ≤ 122
    · simp only [c, ↓reduceIte]
      have c' := (le_c b 122 (by omega)).mp c
      rw [UInt8.toNat_sub_of_le _ _ (by rw [UInt8.le_iff_toNat_le, h32]; omega), h32, Nat.min_def]
      split <;> omega
    · simp only [c, ↓reduceIte]
      have c' : ¬ b.toNat ≤ 122 := fun h' => c ((le_c b 122 (by omega)).mpr h')
      rw [show ((122 : UInt8) - 32).toNat = 90 by decide, Nat.min_def]; split <;> omega

theorem foldOne_any (a b x : UInt8) : (foldOne (a, b)).any (inR x) =
    decide ((¬(b.toNat < 65 ∨ a.toNat > 90) ∧ max a.toNat 65 + 32 ≤ x.toNat ∧ x.toNat ≤ min b.toNat 90 + 32) ∨
      (¬(b.toNat < 97 ∨ a.toNat > 122) ∧ max a.toNat 97 - 32 ≤ x.toNat ∧ x.toNat ≤ min b.toNat 122 - 32)) := by
  have ha := a.toNat_lt; have hb := b.toNat_lt
  simp only [foldOne, List.any_append]
  have e1 : (b < 65 || a > 90) = decide (b.toNat < 65 ∨ a.toNat > 90) := by
    simp [UInt8.lt_iff_toNat_lt, c_toNat 65 (by omega), c_toNat 90 (by omega)]
  have e2 : (b < 97 || a > 122) = decide (b.toNat < 97 ∨ a.toNat > 122) := by
    simp [UInt8.lt_iff_toNat_lt, c_toNat 97 (by omega), c_toNat 122 (by omega)]
  cases h1 : (b < 65 || a > 90) <;> cases h2 : (b < 97 || a > 122)
  all_goals
    have h1' := h1; have h2' := h2
    rw [e1] at h1'; rw [e2] at h2'
    simp only [decide_eq_true_eq, decide_eq_false_iff_not] at h1' h2'
    simp only [Bool.false_eq_true, ↓reduceIte, List.any_nil, List.any_cons, Bool.or_false,
      Bool.false_or, inR_nat]
  · obtain ⟨u1, u2⟩ := up_toNat a b h1
    obtain ⟨l1, l2⟩ := lo_toNat a b h2
    rw [u1, u2, l1, l2, Bool.eq_iff_iff]; simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
  · obtain ⟨u1, u2⟩ := up_toNat a b h1
    rw [u1, u2, decide_eq_decide]; omega
  · obtain ⟨l1, l2⟩ := lo_toNat a b h2
    rw [l1, l2, decide_eq_decide]; omega
  · rw [eq_comm, decide_eq_false_iff_not]; omega

theorem toLower_toNat (x : UInt8) :
    (toLower x).toNat = if 65 ≤ x.toNat ∧ x.toNat ≤ 90 then x.toNat + 32 else x.toNat := by
  have hx := x.toNat_lt
  simp only [toLower, isUpper]
  by_cases h : 65 ≤ x.toNat ∧ x.toNat ≤ 90
  · have : (decide (65 ≤ x) && decide (x ≤ 90)) = true := by
      simp [UInt8.le_iff_toNat_le, c_toNat 65 (by omega), c_toNat 90 (by omega)]; omega
    simp only [this, ↓reduceIte, h, and_self, UInt8.toNat_add, c_toNat 32 (by omega)]; omega
  · have : (decide (65 ≤ x) && decide (x ≤ 90)) = false := by
      simp [UInt8.le_iff_toNat_le, c_toNat 65 (by omega), c_toNat 90 (by omega)]; omega
    simp only [this, h, Bool.false_eq_true, ↓reduceIte]

/-- Each range with its folded copies contains `x` iff it contains `toLower x`. -/
theorem fold_point (r : UInt8 × UInt8) (x : UInt8) :
    (inR x r || (foldOne r).any (inR x)) = (inR (toLower x) r || (foldOne r).any (inR (toLower x))) := by
  obtain ⟨a, b⟩ := r
  rw [foldOne_any, foldOne_any, inR_nat, inR_nat, toLower_toNat, Bool.eq_iff_iff]
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  exact fold_point_nat a.toNat b.toNat x.toNat

theorem foldRanges_any (rs : List (UInt8 × UInt8)) (x : UInt8) :
    (foldRanges rs).any (inR x) = rs.any (fun r => inR x r || (foldOne r).any (inR x)) := by
  simp only [foldRanges, List.any_append, List.any_flatMap]
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.any_cons]
    rw [← ih]
    obtain ⟨a, b⟩ := r
    simp only [foldOne]
    cases inR x (a, b) <;> cases (List.any rs (inR x)) <;> simp [Bool.or_comm, Bool.or_left_comm]

/-- **A case-insensitive class cannot tell a byte from its lower case.** -/
theorem foldRanges_closed (neg : Bool) (rs : List (UInt8 × UInt8)) (x : UInt8) :
    CClass.mem ⟨neg, foldRanges rs⟩ x = CClass.mem ⟨neg, foldRanges rs⟩ (toLower x) := by
  have h1 : CClass.mem ⟨neg, foldRanges rs⟩ x = ((foldRanges rs).any (inR x) != neg) := rfl
  have h2 : CClass.mem ⟨neg, foldRanges rs⟩ (toLower x) = ((foldRanges rs).any (inR (toLower x)) != neg) := rfl
  rw [h1, h2, foldRanges_any, foldRanges_any]
  clear h1 h2
  congr 1
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [List.any_cons, fold_point r x, ih]

/-! ## Case-closed regexes -/

/-- Every class in the regex contains a byte iff it contains its lower case. -/
def CaseClosed : Re → Prop
  | .cls c => ∀ x, c.mem x = c.mem (toLower x)
  | .seq a b => CaseClosed a ∧ CaseClosed b
  | .alt a b => CaseClosed a ∧ CaseClosed b
  | .star a => CaseClosed a
  | .none => True
  | .eps => True

theorem mkCls_closed (neg : Bool) (rs : List (UInt8 × UInt8)) : CaseClosed (mkCls true neg rs) :=
  fun x => foldRanges_closed neg rs x

theorem u8_all {P : UInt8 → Prop} (h : ∀ n, n < 256 → P n.toUInt8) (x : UInt8) : P x := by
  have := h x.toNat x.toNat_lt
  simpa using this

theorem dotRe_nat : ∀ n, n < 256 →
    CClass.mem ⟨true, [rng 10 10]⟩ n.toUInt8 = CClass.mem ⟨true, [rng 10 10]⟩ (toLower n.toUInt8) := by
  decide +kernel

theorem nl_nat : ∀ n, n < 256 →
    CClass.mem ⟨false, [rng 10 10]⟩ n.toUInt8 = CClass.mem ⟨false, [rng 10 10]⟩ (toLower n.toUInt8) := by
  decide +kernel

theorem dotRe_closed : CaseClosed dotRe :=
  u8_all (P := fun x => CClass.mem ⟨true, [rng 10 10]⟩ x = CClass.mem ⟨true, [rng 10 10]⟩ (toLower x)) dotRe_nat

theorem anyByte_closed : CaseClosed anyByte := by intro x; rfl

theorem dollarRe_closed : CaseClosed dollarRe :=
  ⟨trivial, u8_all (P := fun x => CClass.mem ⟨false, [rng 10 10]⟩ x =
    CClass.mem ⟨false, [rng 10 10]⟩ (toLower x)) nl_nat⟩

theorem lowerB_append (s t : Bytes) : lowerB (s ++ t) = lowerB s ++ lowerB t := by
  simp [lowerB]

/-- A case-closed regex matches a word iff it matches the word lower-cased (→). -/
theorem matches_lower {r : Re} {s : Bytes} (h : Matches r s) (hc : CaseClosed r) :
    Matches r (lowerB s) := by
  induction h with
  | eps => exact Matches.eps
  | @cls c x hm =>
    exact Matches.cls (by rw [← hc x]; exact hm)
  | seq _ _ iha ihb => rw [lowerB_append]; exact Matches.seq (iha hc.1) (ihb hc.2)
  | altL _ ih => exact Matches.altL (ih hc.1)
  | altR _ ih => exact Matches.altR (ih hc.2)
  | starNil => exact Matches.starNil
  | starCons _ _ iha ihb => rw [lowerB_append]; exact Matches.starCons (iha hc) (ihb hc)

/-- (←): what a case-closed regex matches lower-cased, it matches as written. -/
theorem matches_of_lower {r : Re} {w : Bytes} (h : Matches r w) (hc : CaseClosed r) :
    ∀ s, w = lowerB s → Matches r s := by
  induction h with
  | eps => intro s hs; simp [lowerB] at hs; subst hs; exact Matches.eps
  | @cls c x hm =>
    intro s hs
    obtain ⟨y, rfl, hy⟩ : ∃ y, s = [y] ∧ toLower y = x := by
      simp only [lowerB] at hs
      match s, hs with
      | [y], hs => exact ⟨y, rfl, by simp at hs; exact hs.symm⟩
    exact Matches.cls (by rw [hc y, hy]; exact hm)
  | @seq a b s1 t1 _ _ iha ihb =>
    intro s hs
    simp only [lowerB] at hs
    obtain ⟨s2, t2, rfl, h1, h2⟩ := List.map_eq_append_iff.mp hs.symm
    exact Matches.seq (iha hc.1 s2 h1.symm) (ihb hc.2 t2 h2.symm)
  | altL _ ih => intro s hs; exact Matches.altL (ih hc.1 s hs)
  | altR _ ih => intro s hs; exact Matches.altR (ih hc.2 s hs)
  | starNil =>
    intro s hs; simp [lowerB] at hs; subst hs; exact Matches.starNil
  | @starCons a s1 t1 _ _ iha ihb =>
    intro s hs
    simp only [lowerB] at hs
    obtain ⟨s2, t2, rfl, h1, h2⟩ := List.map_eq_append_iff.mp hs.symm
    exact Matches.starCons (iha hc s2 h1.symm) (ihb hc t2 h2.symm)

theorem matches_lower_iff (r : Re) (hc : CaseClosed r) (s : Bytes) :
    Matches r s ↔ Matches r (lowerB s) :=
  ⟨fun h => matches_lower h hc, fun h => matches_of_lower h hc s rfl⟩

/-! ## The parser builds case-closed regexes under `~*` -/

theorem repeatRe_closed (a : Re) (ha : CaseClosed a) : ∀ n, CaseClosed (repeatRe a n)
  | 0 => trivial
  | n + 1 => ⟨ha, repeatRe_closed a ha n⟩

theorem optRe_closed (a : Re) (ha : CaseClosed a) : ∀ k, CaseClosed (boundedRe.optRe a k)
  | 0 => trivial
  | k + 1 => ⟨trivial, ha, optRe_closed a ha k⟩

theorem boundedRe_closed (a : Re) (ha : CaseClosed a) (n : Nat) (m : Option Nat) :
    CaseClosed (boundedRe a n m) := by
  cases m with
  | none => exact ⟨repeatRe_closed a ha n, ha⟩
  | some m => exact ⟨repeatRe_closed a ha n, optRe_closed a ha _⟩

theorem parseQuant_closed (a : Re) (ha : CaseClosed a) (s : Bytes) (q : Re) (r : Bytes)
    (h : parseQuant a s = .ok (q, r)) : CaseClosed q := by
  unfold parseQuant at h
  split at h
  · cases h; exact ha
  · cases h; exact ⟨ha, ha⟩
  · cases h; exact ⟨ha, trivial⟩
  · split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · cases h; exact boundedRe_closed a ha _ _
    · cases h; exact ha
  · cases h; exact ha

theorem parse_closed : ∀ fuel : Nat,
    (∀ s r rest, parseAlt true fuel s = .ok (r, rest) → CaseClosed r) ∧
    (∀ s acc r rest, CaseClosed acc → parseSeq true fuel s acc = .ok (r, rest) → CaseClosed r) ∧
    (∀ s r rest, parseAtom true fuel s = .ok (r, rest) → CaseClosed r)
  | 0 => by
    refine ⟨?_, ?_, ?_⟩
    · intro s r rest h; simp [parseAlt] at h
    · intro s acc r rest _ h; simp [parseSeq] at h
    · intro s r rest h; simp [parseAtom] at h
  | n + 1 => by
    obtain ⟨ihA, ihS, ihT⟩ := parse_closed n
    refine ⟨?_, ?_, ?_⟩
    · intro s r rest h
      simp only [parseAlt, bind, Except.bind] at h
      split at h
      · cases h
      · rename_i v hv
        obtain ⟨a, r1⟩ := v
        have ha := ihS s .eps a r1 trivial hv
        simp only at h
        split at h
        · split at h
          · cases h
          · rename_i w hw
            obtain ⟨b, r2⟩ := w
            simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            exact ⟨ha, ihA _ b r2 hw⟩
        · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ha
    · intro s acc r rest hacc h
      match s, h with
      | [], h => simp [parseSeq, pure, Except.pure] at h; rw [← h.1]; exact hacc
      | c :: cs, h =>
        simp only [parseSeq] at h
        split at h
        · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
          rw [← h.1]; exact hacc
        · simp only [bind, Except.bind] at h
          split at h
          · cases h
          · rename_i v hv
            obtain ⟨atom, r1⟩ := v
            have hat := ihT _ atom r1 hv
            simp only at h
            split at h
            · cases h
            · rename_i w hw
              obtain ⟨q, r2⟩ := w
              have hq := parseQuant_closed atom hat r1 q r2 hw
              simp only at h
              refine ihS r2 _ r rest ?_ h
              split
              · exact hq
              · exact ⟨hacc, hq⟩
    · intro s r rest h
      match s, h with
      | [], h => simp [parseAtom] at h
      | c :: cs, h =>
        simp only [parseAtom] at h
        split at h
        · split at h
          · cases h
          · rename_i body hb
            simp only [bind, Except.bind] at h
            split at h
            · cases h
            · rename_i v hv
              obtain ⟨a, r1⟩ := v
              simp only at h
              split at h
              · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
                rw [← h.1]; exact ihA _ _ _ hv
              · simp [throw, throwThe, MonadExceptOf.throw] at h
        · split at h
          · split at h
            · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
              rw [← h.1]; exact mkCls_closed _ _
            · cases h
          · split at h
            · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
              rw [← h.1]; exact dotRe_closed
            · split at h
              · split at h
                · cases h
                · split at h
                  · cases h
                  · split at h
                    · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
                      rw [← h.1]; exact mkCls_closed _ _
                    · split at h
                      · cases h
                      · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
                        rw [← h.1]; exact mkCls_closed _ _
              · split at h
                · cases h
                · split at h
                  · cases h
                  · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
                    rw [← h.1]; exact mkCls_closed _ _

theorem compileAlt_closed (pat : Bytes) (r : Re) (h : compileAlt true pat = .ok r) : CaseClosed r := by
  obtain ⟨core, hcore, _⟩ := compileAlt_spec true pat r h
  have hc := (parse_closed _).1 _ core [] hcore
  unfold compileAlt at h
  simp only [bind, Except.bind, hcore] at h
  simp only [List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte, pure, Except.pure,
    Except.ok.injEq] at h
  subst h
  have hs : CaseClosed (if startAnchored pat = true then core else .seq (.star anyByte) core) := by
    split
    · exact hc
    · exact ⟨anyByte_closed, hc⟩
  split
  · exact ⟨hs, dollarRe_closed⟩
  · exact ⟨hs, anyByte_closed⟩

theorem compileAlts_closed : ∀ (qs : List Bytes) (r : Re), compileAlts true qs = .ok r → CaseClosed r
  | [], r, h => by simp [compileAlts] at h; rw [← h]; trivial
  | [q], r, h => compileAlt_closed q r h
  | q :: q2 :: qs, r, h => by
    simp only [compileAlts, bind, Except.bind, pure, Except.pure] at h
    split at h
    · cases h
    · rename_i ra hra
      split at h
      · cases h
      · rename_i rb hrb
        cases h
        exact ⟨compileAlt_closed q ra hra, compileAlts_closed (q2 :: qs) rb hrb⟩

/-- **`~*` ignores ASCII case**: a regex compiled case-insensitively matches a URI iff it matches
the URI in lower case. -/
theorem compileRegex_ci_lower (p : Bytes) (r : Re) (h : compileRegex true p = .ok r) (s : Bytes) :
    Matches r s ↔ Matches r (lowerB s) :=
  matches_lower_iff r (compileAlts_closed _ r (compileRegex_inner true p r h).1) s

end LeanNginx.Proofs
