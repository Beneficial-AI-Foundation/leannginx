import LeanNginx.Proofs.Route
/-! Lemmas for encoding, escaping, header rendering, ranges, and selection. -/

set_option linter.unusedSimpArgs false

namespace LeanNginx.Proofs
open LeanNginx

/-! ## Percent-encoding -/

theorem hexVal_hexUpper : ∀ n, n < 16 → hexVal? (hexUpper n) = some n := by decide +kernel

theorem pathSafe_ne_pct_nat : ∀ n, n < 256 → pathSafeByte n.toUInt8 = true → n ≠ 37 := by
  decide +kernel

theorem pathSafe_ne_pct (c : UInt8) (h : pathSafeByte c = true) : c ≠ 37 := by
  intro e
  have := pathSafe_ne_pct_nat c.toNat c.toNat_lt (by simpa using h)
  subst e; exact this rfl

theorem percentDecode_cons (c : UInt8) (rest : Bytes) (hc : c ≠ 37) :
    percentDecode (c :: rest) = (c :: ·) <$> percentDecode rest := by
  rw [percentDecode.eq_def]
  split
  · simp at *
  · rename_i heq; cases heq; exact absurd rfl hc
  · rename_i heq; cases heq; exact absurd rfl hc
  · rename_i heq; cases heq; rfl

theorem percentDecode_percentEncode : ∀ b, percentDecode (percentEncode b) = some b
  | [] => rfl
  | c :: rest => by
    have ih := percentDecode_percentEncode rest
    unfold percentEncode
    split
    · rename_i hs
      rw [percentDecode_cons _ _ (pathSafe_ne_pct c hs), ih]; rfl
    · have h1 : c.toNat / 16 < 16 := by have := c.toNat_lt; omega
      have h2 : c.toNat % 16 < 16 := Nat.mod_lt _ (by decide)
      simp only [percentDecode, bind, Option.bind, hexVal_hexUpper _ h1, hexVal_hexUpper _ h2, ih, pure]
      congr
      have : c.toNat / 16 * 16 + c.toNat % 16 = c.toNat := by omega
      rw [this]; simp

theorem proxySafe_ne_pct_nat : ∀ n, n < 256 → proxySafeByte n.toUInt8 = true → n ≠ 37 := by
  decide +kernel

theorem proxySafe_ne_pct (c : UInt8) (h : proxySafeByte c = true) : c ≠ 37 := by
  intro e
  have := proxySafe_ne_pct_nat c.toNat c.toNat_lt (by simpa using h)
  subst e; exact this rfl

theorem percentDecode_percentEncodeStrict : ∀ b, percentDecode (percentEncodeStrict b) = some b
  | [] => rfl
  | c :: rest => by
    have ih := percentDecode_percentEncodeStrict rest
    unfold percentEncodeStrict
    split
    · rename_i hs
      rw [percentDecode_cons _ _ (proxySafe_ne_pct c hs), ih]; rfl
    · have h1 : c.toNat / 16 < 16 := by have := c.toNat_lt; omega
      have h2 : c.toNat % 16 < 16 := Nat.mod_lt _ (by decide)
      simp only [percentDecode, bind, Option.bind, hexVal_hexUpper _ h1, hexVal_hexUpper _ h2, ih, pure]
      congr
      have : c.toNat / 16 * 16 + c.toNat % 16 = c.toNat := by omega
      rw [this]; simp

theorem hexUpper_proxySafe : ∀ n, n < 16 → proxySafeByte (hexUpper n) = true := by decide +kernel

theorem percentEncodeStrict_bytes : ∀ b, ∀ c ∈ percentEncodeStrict b, proxySafeByte c = true ∨ c = 37
  | [] => by simp [percentEncodeStrict]
  | c :: rest => by
    have ih := percentEncodeStrict_bytes rest
    unfold percentEncodeStrict
    split
    · rename_i hs
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact Or.inl hs
      · exact ih x hx
    · intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | rfl | rfl | hx
      · exact Or.inr rfl
      · exact Or.inl (hexUpper_proxySafe _ (by have := c.toNat_lt; omega))
      · exact Or.inl (hexUpper_proxySafe _ (Nat.mod_lt _ (by decide)))
      · exact ih x hx

theorem percentEncode_byte_ok : ∀ b, ∀ c ∈ percentEncode b, pathSafeByte c = true ∨ c = 37 ∨ isAlpha c ∨ isDigit c
  | [] => by simp [percentEncode]
  | c :: rest => by
    have ih := percentEncode_byte_ok rest
    unfold percentEncode
    split
    · rename_i hs
      intro x hx
      cases List.mem_cons.mp hx with
      | inl e => subst e; exact Or.inl hs
      | inr e => exact ih x e
    · intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with e | e | e | e
      · exact Or.inr (Or.inl e)
      · subst e; have := hexUpper_ok (c.toNat / 16) (by have := c.toNat_lt; omega); exact Or.inr (Or.inr this)
      · subst e; exact Or.inr (Or.inr (hexUpper_ok _ (Nat.mod_lt _ (by decide))))
      · exact ih x e
where
  hexUpper_ok : ∀ n, n < 16 → isAlpha (hexUpper n) = true ∨ isDigit (hexUpper n) = true := by
    decide +kernel

/-! ## HTML escaping -/

theorem htmlEscape_safe : ∀ b, ∀ c ∈ htmlEscape b, c ≠ 60 ∧ c ≠ 62 ∧ c ≠ 34
  | [] => by simp [htmlEscape]
  | c :: rest => by
    have ih := htmlEscape_safe rest
    intro x hx
    simp only [htmlEscape, List.mem_append] at hx
    rcases hx with hx | hx
    · split at hx
      · revert x; decide
      · split at hx
        · revert x; decide
        · split at hx
          · revert x; decide
          · split at hx
            · revert x; decide
            · simp at hx; subst hx
              simp_all [beq_iff_eq]
    · exact ih x hx

/-! ## Header rendering -/

theorem fieldByteOk_nat : ∀ n, n < 256 → fieldByteOk n.toUInt8 = true → n ≠ 0 ∧ n ≠ 10 ∧ n ≠ 13 := by
  decide +kernel

theorem dropWhile_head_not {p : UInt8 → Bool} : ∀ (l : Bytes) (c : UInt8),
    (l.dropWhile p).head? = some c → p c = false
  | [], c, h => by simp at h
  | a :: l, c, h => by
    rw [List.dropWhile_cons] at h
    split at h
    · exact dropWhile_head_not l c h
    · rename_i ha; simp at h; subst h; simpa using ha

theorem dropWhile_getLast {p : UInt8 → Bool} : ∀ (l : Bytes) (c : UInt8),
    (l.dropWhile p).getLast? = some c → l.getLast? = some c
  | [], c, h => by simp at h
  | a :: l, c, h => by
    rw [List.dropWhile_cons] at h
    split at h
    · have := dropWhile_getLast l c h
      cases l with
      | nil => simp at this
      | cons b l' => rw [List.getLast?_cons_cons]; exact this
    · exact h

theorem mem_dropWhile {p : UInt8 → Bool} : ∀ (l : Bytes) (c : UInt8), c ∈ l.dropWhile p → c ∈ l
  | [], c, h => by simp at h
  | a :: l, c, h => by
    rw [List.dropWhile_cons] at h
    split at h
    · exact List.mem_cons_of_mem _ (mem_dropWhile l c h)
    · exact h

theorem dropWhile_self {p : UInt8 → Bool} : ∀ (l : Bytes), (∀ c ∈ l, p c = false) → l.dropWhile p = l
  | [], _ => rfl
  | a :: l, h => by
    rw [List.dropWhile_cons, if_neg (by simp [h a List.mem_cons_self])]

theorem trimWS_mem (b : Bytes) (c : UInt8) (h : c ∈ trimWS b) : c ∈ b := by
  unfold trimWS at h
  rw [List.mem_reverse] at h
  have h2 := mem_dropWhile _ c h
  rw [List.mem_reverse] at h2
  exact mem_dropWhile _ c h2

/-- A trimmed value starts with no blank. -/
theorem trimWS_head (b : Bytes) (c : UInt8) (h : (trimWS b).head? = some c) : isWS c = false := by
  unfold trimWS at h
  rw [List.head?_reverse] at h
  have h2 := dropWhile_getLast _ c h
  rw [List.getLast?_reverse] at h2
  exact dropWhile_head_not _ c h2

/-- A trimmed value ends with no blank. -/
theorem trimWS_last (b : Bytes) (c : UInt8) (h : (trimWS b).getLast? = some c) : isWS c = false := by
  unfold trimWS at h
  rw [List.getLast?_reverse] at h
  exact dropWhile_head_not _ c h

theorem trimWS_noWS (b : Bytes) (h : ∀ c ∈ b, isWS c = false) : trimWS b = b := by
  unfold trimWS
  rw [dropWhile_self b h, dropWhile_self b.reverse (fun c hc => h c (List.mem_reverse.mp hc)),
    List.reverse_reverse]

theorem trimWS_eq_self (x : Bytes) (h1 : ∀ c, x.head? = some c → isWS c = false)
    (h2 : ∀ c, x.getLast? = some c → isWS c = false) : trimWS x = x := by
  unfold trimWS
  have e1 : x.dropWhile isWS = x := by
    cases x with
    | nil => rfl
    | cons a l => rw [List.dropWhile_cons, if_neg (by simp [h1 a rfl])]
  rw [e1]
  have e2 : x.reverse.dropWhile isWS = x.reverse := by
    cases hx : x.reverse with
    | nil => rfl
    | cons a l =>
      have : x.getLast? = some a := by rw [← List.head?_reverse, hx]; rfl
      rw [List.dropWhile_cons, if_neg (by simp [h2 a this])]
  rw [e2, List.reverse_reverse]

theorem trimWS_cons_ws (c : UInt8) (x : Bytes) (hc : isWS c = true) : trimWS (c :: x) = trimWS x := by
  unfold trimWS; rw [List.dropWhile_cons, if_pos hc]

theorem trimWS_trimWS (b : Bytes) : trimWS (trimWS b) = trimWS b :=
  trimWS_eq_self _ (trimWS_head b) (trimWS_last b)

theorem mem_cleanValue (v : Bytes) (c : UInt8) (h : c ∈ cleanValue v) : fieldByteOk c = true := by
  unfold cleanValue at h
  exact (List.mem_filter.mp (trimWS_mem _ c h)).2

theorem mem_cleanName (n : Bytes) (c : UInt8) (h : c ∈ cleanName n) : isTChar c = true := by
  unfold cleanName at h
  dsimp only at h
  split at h
  · simp at h; rcases h with rfl | rfl <;> decide
  · exact (List.mem_filter.mp h).2

theorem cleanName_ne_nil (n : Bytes) : cleanName n ≠ [] := by
  unfold cleanName
  dsimp only
  split
  · simp
  · rename_i h; simpa using h

theorem cleanValue_safe (v : Bytes) : ∀ c ∈ cleanValue v, c ≠ 0 ∧ c ≠ 10 ∧ c ≠ 13 := by
  intro c hc
  have := fieldByteOk_nat c.toNat c.toNat_lt (by simpa using mem_cleanValue v c hc)
  refine ⟨?_, ?_, ?_⟩ <;> intro e <;> subst e <;> simp at this

theorem tchar_nat : ∀ n, n < 256 → isTChar n.toUInt8 = true →
    n ≠ 0 ∧ n ≠ 10 ∧ n ≠ 13 ∧ n ≠ 32 ∧ n ≠ 58 := by
  decide +kernel

theorem cleanName_safe (n : Bytes) : ∀ c ∈ cleanName n, c ≠ 0 ∧ c ≠ 10 ∧ c ≠ 13 ∧ c ≠ 32 ∧ c ≠ 58 := by
  intro c hc
  have := tchar_nat c.toNat c.toNat_lt (by simpa using mem_cleanName n c hc)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro e <;> subst e <;> simp at this

/-! ## Ranges -/

theorem sel_bounds (size : Nat) (s : ByteSpec) (a b : Nat) (h : s.sel size = some (a, b)) :
    a ≤ b ∧ b < size := by
  cases s with
  | span f l =>
    simp only [ByteSpec.sel] at h
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      simp only [Option.some.injEq, Prod.mk.injEq] at h; omega
    · cases h
  | tail f =>
    simp only [ByteSpec.sel] at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; omega
    · cases h
  | suffix n =>
    simp only [ByteSpec.sel] at h
    split at h
    · cases h
    · rename_i hz
      simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hz
      simp only [Option.some.injEq, Prod.mk.injEq] at h; omega

theorem mem_sel (size : Nat) (ss : List ByteSpec) (p : Nat × Nat)
    (h : p ∈ ss.filterMap (·.sel size)) : p.1 ≤ p.2 ∧ p.2 < size := by
  obtain ⟨s, -, hs⟩ := List.mem_filterMap.mp h
  exact sel_bounds size s p.1 p.2 hs

/-- The parts a range answer carries lie inside the file; a multipart answer has at least two,
and together they are not longer than the file or `maxMultipart`. -/
theorem rangeOfParts_bounds (size : Nat) (ps : List (Nat × Nat))
    (hp : ∀ p ∈ ps, p.1 ≤ p.2 ∧ p.2 < size) :
    (∀ a b, rangeOfParts size ps = .part a b → a ≤ b ∧ b < size) ∧
    (∀ qs, rangeOfParts size ps = .multi qs →
      qs = ps ∧ 2 ≤ qs.length ∧ partsLen qs ≤ size ∧ partsLen qs ≤ maxMultipart) := by
  match ps with
  | [] => simp [rangeOfParts]
  | [p] =>
    refine ⟨fun a b h => ?_, fun qs h => by simp [rangeOfParts] at h⟩
    simp only [rangeOfParts, RangeRes.part.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact hp p (by simp)
  | p :: q :: rest =>
    constructor
    · intro a b h
      simp only [rangeOfParts] at h
      split at h <;> cases h
    · intro qs h
      simp only [rangeOfParts] at h
      split at h
      · cases h
      · rename_i hc
        simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Nat.not_lt] at hc
        cases h
        exact ⟨rfl, by simp, hc.1, hc.2⟩

theorem resolveRange_parts (size : Nat) (spec : Bytes) :
    (∀ a b, resolveRange size spec = .part a b → a ≤ b ∧ b < size) ∧
    (∀ qs, resolveRange size spec = .multi qs →
      (∀ p ∈ qs, p.1 ≤ p.2 ∧ p.2 < size) ∧ 2 ≤ qs.length ∧ partsLen qs ≤ size ∧
        partsLen qs ≤ maxMultipart) := by
  unfold resolveRange
  split
  · simp
  · simp
  · rename_i ss _
    have hb := rangeOfParts_bounds size _ (mem_sel size ss)
    refine ⟨hb.1, fun qs h => ?_⟩
    obtain ⟨rfl, h2, h3, h4⟩ := hb.2 qs h
    exact ⟨mem_sel size ss, h2, h3, h4⟩

theorem resolveRange_bounds (size : Nat) (spec : Bytes) (a b : Nat)
    (h : resolveRange size spec = .part a b) : a ≤ b ∧ b < size :=
  (resolveRange_parts size spec).1 a b h

theorem rangeFor_bounds (req : Request) (size : Nat) (a b : Nat)
    (h : rangeFor req size = .part a b) : a ≤ b ∧ b < size := by
  unfold rangeFor at h
  split at h
  · split at h
    · exact resolveRange_bounds _ _ _ _ h
    · cases h
  · cases h

/-- A 206 answer is the range `rangeFor` resolved. -/
theorem fileAnswer_part (req : Request) (size : Nat) (tag : Bytes) (lm now : Int) (a b : Nat)
    (h : fileAnswer req size tag lm now = .part a b) : rangeFor req size = .part a b := by
  unfold fileAnswer at h
  split at h
  · cases h
  · split at h
    · cases h
    · cases h
    · split at h
      · rename_i hrr
        split at h
        · split at h
          · cases h; exact hrr
          · cases h
        · cases h; exact hrr
      · split at h
        · split at h <;> cases h
        · cases h
      · cases h

theorem fileAnswer_multi (req : Request) (size : Nat) (tag : Bytes) (lm now : Int)
    (ps : List (Nat × Nat)) (h : fileAnswer req size tag lm now = .multi ps) :
    rangeFor req size = .multi ps := by
  unfold fileAnswer at h
  split at h
  · cases h
  · split at h
    · cases h
    · cases h
    · split at h
      · split at h
        · split at h <;> cases h
        · cases h
      · rename_i hrr
        split at h
        · split at h
          · cases h; exact hrr
          · cases h
        · cases h; exact hrr
      · cases h

theorem rangeFor_multi (req : Request) (size : Nat) (ps : List (Nat × Nat))
    (h : rangeFor req size = .multi ps) : ∃ spec, resolveRange size spec = .multi ps := by
  unfold rangeFor at h
  split at h
  · split at h
    · exact ⟨_, h⟩
    · cases h
  · cases h

/-- The parts of a multipart answer lie inside the file: at least two, together not longer than
the file or `maxMultipart`. -/
theorem fileAnswer_multi_bounds (req : Request) (size : Nat) (tag : Bytes) (lm now : Int)
    (ps : List (Nat × Nat)) (h : fileAnswer req size tag lm now = .multi ps) :
    (∀ p ∈ ps, p.1 ≤ p.2 ∧ p.2 < size) ∧ 2 ≤ ps.length ∧ partsLen ps ≤ size ∧
      partsLen ps ≤ maxMultipart := by
  obtain ⟨spec, hs⟩ := rangeFor_multi req size ps (fileAnswer_multi req size tag lm now ps h)
  exact (resolveRange_parts size spec).2 ps hs

theorem fileAnswer_part_bounds (req : Request) (size : Nat) (tag : Bytes) (lm now : Int) (a b : Nat)
    (h : fileAnswer req size tag lm now = .part a b) : a ≤ b ∧ b < size :=
  rangeFor_bounds req size a b (fileAnswer_part req size tag lm now a b h)

/-! ## Host bytes -/

theorem hostByteOk_nat : ∀ n, n < 256 → hostByteOk n.toUInt8 = true →
    n ≠ 0 ∧ n ≠ 10 ∧ n ≠ 13 ∧ n ≠ 32 ∧ n ≠ 47 ∧ n ≠ 34 ∧ n ≠ 60 := by
  decide +kernel


/-! ## Header framing: line counts -/

theorem decDigits_go_digits : ∀ fuel n (acc : Bytes), ∀ c ∈ decDigits.go fuel n acc, c ∈ acc ∨ isDigit c = true
  | 0, n, acc => by intro c hc; exact Or.inl hc
  | fuel + 1, n, acc => by
    intro c hc
    have hd : isDigit (48 + n % 10).toUInt8 = true := by
      have : n % 10 < 10 := Nat.mod_lt _ (by decide)
      have key : ∀ m, m < 10 → isDigit (48 + m).toUInt8 = true := by decide +kernel
      exact key _ this
    simp only [decDigits.go] at hc
    split at hc
    · rcases List.mem_cons.mp hc with rfl | h
      · exact Or.inr hd
      · exact Or.inl h
    · rcases decDigits_go_digits fuel (n / 10) _ c hc with h | h
      · rcases List.mem_cons.mp h with rfl | h
        · exact Or.inr hd
        · exact Or.inl h
      · exact Or.inr h

theorem decDigits_no_lf (n : Nat) : (decDigits n).count 10 = 0 := by
  apply List.count_eq_zero.mpr
  intro hm
  rcases decDigits_go_digits _ n [] 10 hm with h | h
  · simp at h
  · exact absurd h (by decide)

theorem reason_no_lf (code : Nat) : (reason code).count 10 = 0 := by
  unfold reason; split <;> decide

theorem count_lf_of_safe (l : Bytes) (h : ∀ c ∈ l, c ≠ 10) : l.count 10 = 0 :=
  List.count_eq_zero.mpr (fun hm => h 10 hm rfl)

theorem statusLine_lf (code : Nat) : (statusLine code).count 10 = 1 := by
  unfold statusLine
  simp only [List.count_append, decDigits_no_lf]
  have hr : ((32 :: reason code) : Bytes).count 10 = 0 := by
    simp [List.count_cons, reason_no_lf]
  rw [hr]; decide

theorem renderField_lf (f : Bytes × Bytes) : (renderField f).count 10 = 1 := by
  unfold renderField
  simp only [List.count_append]
  rw [count_lf_of_safe _ (fun c hc => (cleanName_safe f.1 c hc).2.1),
      count_lf_of_safe _ (fun c hc => (cleanValue_safe f.2 c hc).2.1)]
  decide

theorem flatMap_renderField_lf : ∀ hs : List (Bytes × Bytes), (hs.flatMap renderField).count 10 = hs.length
  | [] => rfl
  | f :: hs => by
    simp only [List.flatMap_cons, List.count_append, renderField_lf, flatMap_renderField_lf hs,
      List.length_cons]
    omega


/-! ## Where a request head ends -/

theorem headEndAt_bound (b : ByteArray) (i e : Nat) (h : headEndAt b i = some e) :
    i < e ∧ e ≤ b.size := by
  unfold headEndAt at h
  split at h
  · split at h
    · rename_i h1; simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
      cases h; omega
    · split at h
      · rename_i _ h2; simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
        cases h; omega
      · cases h
  · cases h

theorem findHeadEndFrom_first (b : ByteArray) :
    ∀ k i, b.size - i = k → ∀ hl e, findHeadEndFrom b i = some (hl, e) →
      i ≤ hl ∧ hl < b.size ∧ headEndAt b hl = some e ∧ ∀ j, i ≤ j → j < hl → headEndAt b j = none := by
  intro k
  induction k with
  | zero =>
    intro i hk hl e h
    rw [findHeadEndFrom] at h
    split at h
    · omega
    · cases h
  | succ k ih =>
    intro i hk hl e h
    rw [findHeadEndFrom] at h
    split at h
    · rename_i hi
      split at h
      · rename_i e' he
        cases h
        exact ⟨Nat.le_refl _, hi, he, fun j h1 h2 => absurd h2 (by omega)⟩
      · rename_i he
        obtain ⟨h1, h2, h3, h4⟩ := ih (i + 1) (by omega) hl e h
        refine ⟨by omega, h2, h3, fun j hj1 hj2 => ?_⟩
        rcases Nat.eq_or_lt_of_le hj1 with rfl | hj
        · exact he
        · exact h4 j (by omega) hj2
    · cases h


/-! ## `splitFirst`, hosts, credentials -/

theorem splitFirst_fst_sub (sep : UInt8) : ∀ b, ∀ c ∈ (splitFirst sep b).1, c ∈ b
  | [] => by simp [splitFirst]
  | x :: rest => by
    intro c hc
    simp only [splitFirst] at hc
    split at hc
    · simp at hc
    · rcases List.mem_cons.mp hc with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (splitFirst_fst_sub sep rest c h)

theorem splitFirst_fst_no_sep (sep : UInt8) : ∀ b, sep ∉ (splitFirst sep b).1
  | [] => by simp [splitFirst]
  | x :: rest => by
    simp only [splitFirst]
    split
    · simp
    · rename_i hx
      intro hm
      rcases List.mem_cons.mp hm with rfl | h
      · simp at hx
      · exact splitFirst_fst_no_sep sep rest h

theorem toLower_hostByteOk_nat : ∀ n, n < 256 → hostByteOk n.toUInt8 = true → hostByteOk (toLower n.toUInt8) = true := by
  decide +kernel

theorem lowerB_hostByteOk (h : Bytes) (hh : ∀ c ∈ h, hostByteOk c = true) : ∀ c ∈ lowerB h, hostByteOk c = true := by
  intro c hc
  simp only [lowerB, List.mem_map] at hc
  obtain ⟨x, hx, rfl⟩ := hc
  have := toLower_hostByteOk_nat x.toNat x.toNat_lt (by simpa using hh x hx)
  simpa using this


/-! ## Safe segments, rooted URIs, suffix matching -/

/-- A `Safe` segment is non-empty and contains no `/`. -/
theorem safe_props (seg : Bytes) (h : Safe seg) : seg ≠ [] ∧ ∀ c ∈ seg, c ≠ 47 := by
  have hs : segOk seg = true := h
  refine ⟨fun he => by rw [he] at hs; simp [segOk] at hs, fun c hc => ?_⟩
  unfold segOk at hs
  simp only [Bool.and_eq_true] at hs
  have hall := hs.2
  rw [List.all_eq_true] at hall
  have hcc := hall c hc
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hcc
  exact hcc.1

/-- **A normalised request URI is rooted and same-origin.** `$uri` always begins with exactly one
`/`: its first byte is `/` and its second byte, if any, is not `/`. So `//evil.com/x` normalises
to `/evil.com/x`, and `return 301 $uri` can never become a protocol-relative redirect to another
host. -/
theorem uri_rooted (np : NPath) (hs : ∀ s ∈ np.segs, Safe s) :
    np.uri.head? = some 47 ∧ np.uri.tail.head? ≠ some 47 := by
  cases hseg : np.segs with
  | nil => simp [NPath.uri, hseg]
  | cons seg rest =>
    have hsafe : Safe seg := hs seg (hseg ▸ List.mem_cons_self)
    obtain ⟨hne, hslash⟩ := safe_props seg hsafe
    cases hs2 : seg with
    | nil => exact absurd hs2 hne
    | cons c s' =>
      have hc : c ≠ 47 := hslash c (hs2 ▸ List.mem_cons_self)
      refine ⟨?_, ?_⟩
      · simp [NPath.uri, hseg, hs2, List.flatMap_cons]
      · simp only [NPath.uri, hseg, hs2, List.flatMap_cons, List.isEmpty_cons, Bool.not_false,
          Bool.and_true, List.cons_append, List.append_assoc, List.append_nil,
          List.tail_cons, List.head?_cons, ne_eq, Option.some.injEq]
        exact hc

/-- `isSuffixB s b` means `b` genuinely ends in `s`. -/
theorem isSuffixB_sound (s b : Bytes) (h : isSuffixB s b = true) : ∃ p, b = p ++ s := by
  unfold isSuffixB at h
  rw [List.isPrefixOf_iff_prefix] at h
  obtain ⟨t, ht⟩ := h
  refine ⟨t.reverse, ?_⟩
  have hh := congrArg List.reverse ht
  simp only [List.reverse_append, List.reverse_reverse] at hh
  exact hh.symm

/-! ## Server selection -/

theorem wildFold_mem (h : Bytes) : ∀ (l : List Server) (acc : Option (Server × Nat)) (b : Server)
    (k : Nat), l.foldl (bestWildcard.wildStep h) acc = some (b, k) →
      acc = some (b, k) ∨ (b ∈ l ∧ 0 < wildScore h b)
  | [], acc, b, k, hf => Or.inl hf
  | s :: rest, acc, b, k, hf => by
    simp only [List.foldl_cons] at hf
    rcases wildFold_mem h rest _ b k hf with h1 | ⟨hm, hk⟩
    · unfold bestWildcard.wildStep at h1
      simp only at h1
      split at h1
      · exact Or.inl h1
      · rename_i hz
        cases acc with
        | none =>
          simp only [Option.some.injEq, Prod.mk.injEq] at h1
          obtain ⟨rfl, _⟩ := h1
          exact Or.inr ⟨List.mem_cons_self, by simp at hz; omega⟩
        | some p =>
          obtain ⟨b0, kb⟩ := p
          simp only at h1
          split at h1
          · simp only [Option.some.injEq, Prod.mk.injEq] at h1
            obtain ⟨rfl, _⟩ := h1
            exact Or.inr ⟨List.mem_cons_self, by simp at hz; omega⟩
          · exact Or.inl h1
    · exact Or.inr ⟨List.mem_cons_of_mem _ hm, hk⟩

/-- The server `bestWildcard` picks is a candidate, and one of its wildcard names matches. -/
theorem bestWildcard_mem (h : Bytes) (cands : List Server) (s : Server)
    (hb : bestWildcard h cands = some s) : s ∈ cands ∧ 0 < wildScore h s := by
  unfold bestWildcard at hb
  cases hf : cands.foldl (bestWildcard.wildStep h) none with
  | none => simp [hf] at hb
  | some p =>
    obtain ⟨b, k⟩ := p
    simp only [hf, Option.map_some, Option.some.injEq] at hb
    subst hb
    rcases wildFold_mem h cands none b k hf with h1 | h1
    · simp at h1
    · exact h1

end LeanNginx.Proofs
