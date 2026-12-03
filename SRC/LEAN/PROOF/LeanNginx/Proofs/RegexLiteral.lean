import PROOF.LeanNginx.Proofs.RegexSyntax
/-! Literal patterns: a regex without metacharacters compiles to a matcher for that string. -/

set_option linter.unusedSimpArgs false

namespace LeanNginx.Proofs
open LeanNginx

/-- The regex `parseSeq` builds from a literal, starting from `acc`. -/
def litSeq (ci : Bool) (acc : Re) : Bytes → Re
  | [] => acc
  | c :: rest =>
    litSeq ci (if acc == .eps then mkCls ci false [rng c c] else .seq acc (mkCls ci false [rng c c])) rest

/-- How a literal byte compares: exactly, or (`~*`) ignoring ASCII case. -/
def foldCase (ci : Bool) (c : UInt8) : UInt8 := if ci then toLower c else c

theorem nonmeta (c : UInt8) (h : isRegexMeta c = false) :
    c ≠ 92 ∧ c ≠ 94 ∧ c ≠ 36 ∧ c ≠ 46 ∧ c ≠ 124 ∧ c ≠ 63 ∧ c ≠ 42 ∧ c ≠ 43 ∧ c ≠ 40 ∧ c ≠ 41 ∧
      c ≠ 91 ∧ c ≠ 93 ∧ c ≠ 123 ∧ c ≠ 125 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rintro rfl; revert h; decide)

theorem parseQuant_lit (a : Re) (rest : Bytes) (h : ∀ c ∈ rest, isRegexMeta c = false) :
    parseQuant a rest = .ok (a, rest) := by
  cases rest with
  | nil => rfl
  | cons d r =>
    have hd := nonmeta d (h d List.mem_cons_self)
    simp only [parseQuant]
    split <;> simp_all

theorem parseAtom_lit (ci : Bool) (f : Nat) (c : UInt8) (rest : Bytes) (hc : isRegexMeta c = false) :
    parseAtom ci (f + 1) (c :: rest) = .ok (mkCls ci false [rng c c], rest) := by
  have := nonmeta c hc
  simp [parseAtom, this, pure, Except.pure]

theorem parseSeq_lit (ci : Bool) : ∀ (p : Bytes) (fuel : Nat) (acc : Re),
    (∀ c ∈ p, isRegexMeta c = false) → 2 * p.length + 1 ≤ fuel →
    parseSeq ci fuel p acc = .ok (litSeq ci acc p, [])
  | [], fuel, acc, _, hf => by
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    rfl
  | c :: rest, fuel, acc, hp, hf => by
    simp only [List.length_cons] at hf
    obtain ⟨g, rfl⟩ : ∃ g, fuel = g + 2 := ⟨fuel - 2, by omega⟩
    have hc := hp c List.mem_cons_self
    have hr : ∀ x ∈ rest, isRegexMeta x = false := fun x hx => hp x (List.mem_cons_of_mem _ hx)
    have hn := nonmeta c hc
    have hb : (c == 124 || c == 41) = false := by simp [hn]
    rw [parseSeq, hb]
    simp only [Bool.false_eq_true, ↓reduceIte, bind, Except.bind]
    rw [parseAtom_lit ci g c rest hc]
    simp only
    rw [parseQuant_lit _ rest hr]
    simp only
    rw [parseSeq_lit ci rest (g + 1) _ hr (by omega)]
    rfl

theorem parseAlt_lit (ci : Bool) (p : Bytes) (hp : ∀ c ∈ p, isRegexMeta c = false) (n : Nat)
    (hn : 2 * p.length + 2 ≤ n) : parseAlt ci n p = .ok (litSeq ci .eps p, []) := by
  obtain ⟨f, rfl⟩ : ∃ f, n = f + 1 := ⟨n - 1, by omega⟩
  simp only [parseAlt, bind, Except.bind]
  rw [parseSeq_lit ci p f .eps hp (by omega)]
  rfl

theorem fold1_nat : ∀ a, a < 256 → ∀ b, b < 256 →
    CClass.mem { neg := false, ranges := foldRanges [rng a.toUInt8 a.toUInt8] } b.toUInt8 =
      (toLower b.toUInt8 == toLower a.toUInt8) := by
  decide +kernel

theorem fold1 (c x : UInt8) :
    CClass.mem { neg := false, ranges := foldRanges [rng c c] } x = (toLower x == toLower c) := by
  have := fold1_nat c.toNat c.toNat_lt x.toNat x.toNat_lt
  simpa using this

theorem mem_single (c x : UInt8) : CClass.mem { neg := false, ranges := [rng c c] } x = (x == c) := by
  simp only [CClass.mem, rng, List.any_cons, List.any_nil, Bool.or_false]
  cases h : (x == c)
  · simp only [beq_eq_false_iff_ne, ne_eq] at h
    have : ¬ (c ≤ x ∧ x ≤ c) := fun ⟨h1, h2⟩ => h (UInt8.le_antisymm h2 h1)
    simpa using this
  · simp only [beq_iff_eq] at h; subst h; simp [UInt8.le_refl]

theorem lit_iff (ci : Bool) (c : UInt8) (w : Bytes) :
    Matches (mkCls ci false [rng c c]) w ↔ ∃ x, w = [x] ∧ foldCase ci x = foldCase ci c := by
  constructor
  · intro h
    obtain ⟨x, rfl, hx⟩ := cls_inv h
    refine ⟨x, rfl, ?_⟩
    cases ci
    · simp only [mkCls, Bool.false_eq_true, ↓reduceIte, mem_single, beq_iff_eq] at hx
      simp [foldCase, hx]
    · simp only [mkCls, ↓reduceIte, fold1, beq_iff_eq] at hx
      simpa [foldCase] using hx
  · rintro ⟨x, rfl, hx⟩
    apply Matches.cls
    cases ci
    · simp only [foldCase, Bool.false_eq_true, ↓reduceIte] at hx
      simp [mkCls, mem_single, hx]
    · simp only [mkCls, ↓reduceIte, fold1]
      simpa [foldCase] using hx

theorem litSeq_iff (ci : Bool) : ∀ (p : Bytes) (acc : Re) (s : Bytes),
    Matches (litSeq ci acc p) s ↔
      ∃ a t, s = a ++ t ∧ Matches acc a ∧ t.map (foldCase ci) = p.map (foldCase ci)
  | [], acc, s => by
    simp only [litSeq, List.map_nil, List.map_eq_nil_iff]
    constructor
    · intro h; exact ⟨s, [], by simp, h, rfl⟩
    · rintro ⟨a, t, rfl, h, rfl⟩; simpa using h
  | c :: rest, acc, s => by
    simp only [litSeq]
    rw [litSeq_iff ci rest]
    have hacc : ∀ a, Matches (if acc == .eps then mkCls ci false [rng c c] else .seq acc (mkCls ci false [rng c c])) a ↔
        ∃ a1 x, a = a1 ++ [x] ∧ Matches acc a1 ∧ foldCase ci x = foldCase ci c := by
      intro a
      split
      · rename_i he
        have he : acc = .eps := by simpa using he
        subst he
        rw [lit_iff]
        constructor
        · rintro ⟨x, rfl, hx⟩; exact ⟨[], x, rfl, Matches.eps, hx⟩
        · rintro ⟨a1, x, rfl, h1, hx⟩; rw [eps_inv h1]; exact ⟨x, rfl, hx⟩
      · rw [seq_iff]
        constructor
        · rintro ⟨a1, a2, rfl, h1, h2⟩
          obtain ⟨x, rfl, hx⟩ := (lit_iff ci c a2).mp h2
          exact ⟨a1, x, rfl, h1, hx⟩
        · rintro ⟨a1, x, rfl, h1, hx⟩
          exact ⟨a1, [x], rfl, h1, (lit_iff ci c _).mpr ⟨x, rfl, hx⟩⟩
    constructor
    · rintro ⟨a, t, rfl, ha, ht⟩
      obtain ⟨a1, x, rfl, h1, hx⟩ := (hacc a).mp ha
      exact ⟨a1, x :: t, by simp, h1, by simp [hx, ht]⟩
    · rintro ⟨a, t, rfl, ha, ht⟩
      cases t with
      | nil => simp at ht
      | cons x t =>
        simp only [List.map_cons, List.cons.injEq] at ht
        exact ⟨a ++ [x], t, by simp, (hacc _).mpr ⟨a, x, rfl, ha, ht.1⟩, ht.2⟩

theorem litSeq_eps_iff (ci : Bool) (p s : Bytes) :
    Matches (litSeq ci .eps p) s ↔ s.map (foldCase ci) = p.map (foldCase ci) := by
  rw [litSeq_iff]
  constructor
  · rintro ⟨a, t, rfl, ha, ht⟩; rw [eps_inv ha]; simpa using ht
  · intro h; exact ⟨[], s, rfl, Matches.eps, h⟩

theorem splitTopAlts_go_plain : ∀ (p cur : Bytes) (done : List Bytes),
    (∀ c ∈ p, c ≠ 92 ∧ c ≠ 91 ∧ c ≠ 40 ∧ c ≠ 41 ∧ c ≠ 124) →
    splitTopAlts.go p 0 false false false cur done = ((cur.reverse ++ p) :: done).reverse
  | [], cur, done, _ => by simp [splitTopAlts.go]
  | c :: rest, cur, done, h => by
    obtain ⟨h1, h2, h3, h4, h5⟩ := h c List.mem_cons_self
    have ih := splitTopAlts_go_plain rest (c :: cur) done (fun x hx => h x (List.mem_cons_of_mem _ hx))
    rw [splitTopAlts.go.eq_def]
    split <;> simp_all

theorem splitTopAlts_plain (p : Bytes) (h : ∀ c ∈ p, c ≠ 92 ∧ c ≠ 91 ∧ c ≠ 40 ∧ c ≠ 41 ∧ c ≠ 124) :
    splitTopAlts p = [p] := by
  simp [splitTopAlts, splitTopAlts_go_plain p [] [] h]

theorem plain_of_nonmeta (p : Bytes) (hp : ∀ c ∈ p, isRegexMeta c = false) :
    ∀ c ∈ p, c ≠ 92 ∧ c ≠ 91 ∧ c ≠ 40 ∧ c ≠ 41 ∧ c ≠ 124 := by
  intro c hc
  have := nonmeta c (hp c hc)
  simp_all

/-- A regex without metacharacters, compiled with `~` or `~*`, matches exactly the URIs that
contain it (with `~*`: ignoring ASCII case). -/
theorem compileRegex_literal_core (ci : Bool) (p : Bytes) (hp : ∀ c ∈ p, isRegexMeta c = false)
    (r : Re) (h : compileRegex ci p = .ok r) (s : Bytes) :
    Matches r s ↔ ∃ a m b, s = a ++ m ++ b ∧ m.map (foldCase ci) = p.map (foldCase ci) := by
  rw [compileRegex_alts ci p r h, splitTopAlts_plain p (plain_of_nonmeta p hp)]
  simp only [List.mem_singleton, exists_eq_left]
  have hsa : startAnchored p = false := by
    cases p with
    | nil => rfl
    | cons c rest => have := nonmeta c (hp c List.mem_cons_self); simp [startAnchored, this.2.1]
  have hds : dropStart p = p := by
    cases p with
    | nil => rfl
    | cons c rest =>
      have := nonmeta c (hp c List.mem_cons_self)
      unfold dropStart; split
      · rename_i heq; simp at heq; exact absurd heq.1 this.2.1
      · rfl
  have hea : endAnchored p = false := by
    simp only [endAnchored, hds, endsWithAnchor, Bool.and_eq_false_iff]
    left
    cases hl : p.getLast? with
    | none => rfl
    | some x =>
      have := nonmeta x (hp x (List.mem_of_getLast? hl))
      simp [this.2.2.1]
  have hbody : altBody p = p := by simp [altBody, hea, hds]
  constructor
  · rintro ⟨r', hr', hm⟩
    obtain ⟨core, hcore, hc⟩ := compileAlt_spec ci p r' hr'
    rw [hbody, parseAlt_lit ci p hp _ (by omega)] at hcore
    cases hcore
    obtain ⟨a, m, b, rfl, hm, _, _⟩ := (hc s).mp hm
    exact ⟨a, m, b, rfl, (litSeq_eps_iff ci p m).mp hm⟩
  · rintro ⟨a, m, b, rfl, hm⟩
    have hok := (compileRegex_inner ci p r h).1
    rw [splitTopAlts_plain p (plain_of_nonmeta p hp)] at hok
    simp only [compileAlts] at hok
    refine ⟨r, hok, ?_⟩
    obtain ⟨core, hcore, hc⟩ := compileAlt_spec ci p r hok
    rw [hbody, parseAlt_lit ci p hp _ (by omega)] at hcore
    cases hcore
    exact (hc _).mpr ⟨a, m, b, rfl, (litSeq_eps_iff ci p m).mpr hm, by simp [hsa], by simp [hea]⟩

/-- `^literal$`: exactly the literal, or the literal followed by one newline (PCRE's `$`). -/
theorem compileRegex_literal_anchored_core (ci : Bool) (p : Bytes) (hp : ∀ c ∈ p, isRegexMeta c = false)
    (r : Re) (h : compileRegex ci (94 :: p ++ [36]) = .ok r) (s : Bytes) :
    Matches r s ↔ ∃ m post, s = m ++ post ∧ m.map (foldCase ci) = p.map (foldCase ci) ∧
      (post = [] ∨ post = [10]) := by
  have hplain : ∀ c ∈ 94 :: p ++ [36], c ≠ 92 ∧ c ≠ 91 ∧ c ≠ 40 ∧ c ≠ 41 ∧ c ≠ 124 := by
    intro c hc
    simp only [List.cons_append, List.mem_cons, List.mem_append, List.mem_singleton] at hc
    rcases hc with rfl | hc | hc
    · decide
    · exact plain_of_nonmeta p hp c hc
    · simp at hc; subst hc; decide
  rw [compileRegex_alts ci _ r h, splitTopAlts_plain _ hplain]
  simp only [List.mem_singleton, exists_eq_left]
  have hsa : startAnchored (94 :: p ++ [36]) = true := rfl
  have hds : dropStart (94 :: p ++ [36]) = p ++ [36] := rfl
  have hea : endAnchored (94 :: p ++ [36]) = true := by
    simp only [endAnchored, hds, endsWithAnchor, List.getLast?_append, List.getLast?_singleton,
      Option.some_or, beq_self_eq_true, List.dropLast_concat, Bool.true_and, beq_iff_eq]
    cases hl : p.reverse with
    | nil => rfl
    | cons x t =>
      have hx : x ∈ p := by rw [← List.mem_reverse, hl]; exact List.mem_cons_self
      have := nonmeta x (hp x hx)
      simp [List.takeWhile_cons, this.1]
  have hbody : altBody (94 :: p ++ [36]) = p := by
    rw [altBody, hea, hds]; simp
  have key : ∀ r', compileAlt ci (94 :: p ++ [36]) = .ok r' → (Matches r' s ↔ ∃ m post, s = m ++ post ∧
      m.map (foldCase ci) = p.map (foldCase ci) ∧ (post = [] ∨ post = [10])) := by
    intro r' hr'
    obtain ⟨core, hcore, hc⟩ := compileAlt_spec ci _ r' hr'
    rw [hbody, parseAlt_lit ci p hp _ (by omega)] at hcore
    cases hcore
    rw [hc s]
    constructor
    · rintro ⟨pre, m, post, rfl, hm, hpre, hpost⟩
      rw [hpre hsa]
      exact ⟨m, post, by simp, (litSeq_eps_iff ci p m).mp hm, hpost hea⟩
    · rintro ⟨m, post, rfl, hm, hpost⟩
      exact ⟨[], m, post, by simp, (litSeq_eps_iff ci p m).mpr hm, fun _ => rfl, fun _ => hpost⟩
  have hok := (compileRegex_inner ci _ r h).1
  rw [splitTopAlts_plain _ hplain] at hok
  simp only [compileAlts] at hok
  constructor
  · rintro ⟨r', hr', hm⟩; exact (key r' hr').mp hm
  · intro hm; exact ⟨r, hok, (key r hok).mpr hm⟩

end LeanNginx.Proofs
