import PROOF.LeanNginx.Proofs.RegexSyntax
/-! Counted repetition (`a{n}`, `a{n,}`, `a{n,m}`), `*`, and the byte classes `\d \w \s` and
`[:name:]`. -/

set_option linter.unusedSimpArgs false

namespace LeanNginx.Proofs
open LeanNginx

/-! ## Repetition -/

/-- `a*` matches exactly the concatenations of any number of pieces each matched by `a`. -/
theorem star_iff (a : Re) (s : Bytes) :
    Matches (.star a) s ↔ ∃ ws : List Bytes, (∀ w ∈ ws, Matches a w) ∧ s = ws.flatten := by
  constructor
  · intro h
    generalize hr : Re.star a = r at h
    induction h with
    | eps => cases hr
    | cls _ => cases hr
    | seq _ _ _ _ => cases hr
    | altL _ _ => cases hr
    | altR _ _ => cases hr
    | starNil => exact ⟨[], by simp, rfl⟩
    | @starCons a' s' t' h1 _ _ ih2 =>
      cases hr
      obtain ⟨ws, hws, rfl⟩ := ih2 rfl
      refine ⟨s' :: ws, ?_, by simp⟩
      intro w hw
      rcases List.mem_cons.mp hw with rfl | hw
      · exact h1
      · exact hws w hw
  · rintro ⟨ws, hws, rfl⟩
    induction ws with
    | nil => exact Matches.starNil
    | cons w ws ih =>
      simp only [List.flatten_cons]
      exact Matches.starCons (hws w List.mem_cons_self)
        (ih (fun v hv => hws v (List.mem_cons_of_mem _ hv)))

/-- `repeatRe a n` (the body of `a{n}`) matches exactly `n` pieces each matched by `a`. -/
theorem repeatRe_iff (a : Re) : ∀ (n : Nat) (s : Bytes),
    Matches (repeatRe a n) s ↔
      ∃ ws : List Bytes, ws.length = n ∧ (∀ w ∈ ws, Matches a w) ∧ s = ws.flatten
  | 0, s => by
    simp only [repeatRe]
    constructor
    · intro h; exact ⟨[], rfl, by simp, eps_inv h⟩
    · rintro ⟨ws, hl, _, rfl⟩
      rw [List.length_eq_zero_iff.mp hl]; exact Matches.eps
  | n + 1, s => by
    simp only [repeatRe, seq_iff, repeatRe_iff a n]
    constructor
    · rintro ⟨s1, t, rfl, h1, ws, hl, hws, rfl⟩
      refine ⟨s1 :: ws, by simp [hl], ?_, by simp⟩
      intro w hw
      rcases List.mem_cons.mp hw with rfl | hw
      · exact h1
      · exact hws w hw
    · rintro ⟨ws, hl, hws, rfl⟩
      cases ws with
      | nil => simp at hl
      | cons w ws =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
        exact ⟨w, ws.flatten, by simp, hws w List.mem_cons_self, ws, hl,
          fun v hv => hws v (List.mem_cons_of_mem _ hv), rfl⟩

theorem optRe_iff (a : Re) : ∀ (k : Nat) (s : Bytes),
    Matches (boundedRe.optRe a k) s ↔
      ∃ ws : List Bytes, ws.length ≤ k ∧ (∀ w ∈ ws, Matches a w) ∧ s = ws.flatten
  | 0, s => by
    simp only [boundedRe.optRe]
    constructor
    · intro h; exact ⟨[], Nat.le_refl _, by simp, eps_inv h⟩
    · rintro ⟨ws, hl, _, rfl⟩
      rw [List.length_eq_zero_iff.mp (Nat.le_zero.mp hl)]; exact Matches.eps
  | k + 1, s => by
    simp only [boundedRe.optRe, alt_iff, seq_iff, optRe_iff a k]
    constructor
    · rintro (h | ⟨s1, t, rfl, h1, ws, hl, hws, rfl⟩)
      · exact ⟨[], by simp, by simp, eps_inv h⟩
      · refine ⟨s1 :: ws, by simp; omega, ?_, by simp⟩
        intro w hw
        rcases List.mem_cons.mp hw with rfl | hw
        · exact h1
        · exact hws w hw
    · rintro ⟨ws, hl, hws, rfl⟩
      cases ws with
      | nil => exact Or.inl Matches.eps
      | cons w ws =>
        simp only [List.length_cons] at hl
        exact Or.inr ⟨w, ws.flatten, by simp, hws w List.mem_cons_self, ws, by omega,
          fun v hv => hws v (List.mem_cons_of_mem _ hv), rfl⟩

theorem allMatch_append {a : Re} {l1 l2 : List Bytes} :
    (∀ w ∈ l1 ++ l2, Matches a w) ↔ (∀ w ∈ l1, Matches a w) ∧ (∀ w ∈ l2, Matches a w) := by
  simp only [List.mem_append]
  exact ⟨fun h => ⟨fun w hw => h w (Or.inl hw), fun w hw => h w (Or.inr hw)⟩,
    fun h w hw => hw.elim (h.1 w) (h.2 w)⟩

/-- **`a{n,m}`** (`n ≤ m`): between `n` and `m` pieces each matched by `a`. -/
theorem boundedRe_some_iff (a : Re) (n m : Nat) (hnm : n ≤ m) (s : Bytes) :
    Matches (boundedRe a n (some m)) s ↔
      ∃ ws : List Bytes, n ≤ ws.length ∧ ws.length ≤ m ∧ (∀ w ∈ ws, Matches a w) ∧ s = ws.flatten := by
  simp only [boundedRe, seq_iff, repeatRe_iff, optRe_iff]
  constructor
  · rintro ⟨s1, t, rfl, ⟨ws1, hl1, hws1, rfl⟩, ⟨ws2, hl2, hws2, rfl⟩⟩
    exact ⟨ws1 ++ ws2, by simp; omega, by simp; omega, allMatch_append.mpr ⟨hws1, hws2⟩, by simp⟩
  · rintro ⟨ws, hn, hm, hws, rfl⟩
    have hws' : ∀ w ∈ ws.take n ++ ws.drop n, Matches a w := by rw [List.take_append_drop]; exact hws
    obtain ⟨h1, h2⟩ := allMatch_append.mp hws'
    exact ⟨(ws.take n).flatten, (ws.drop n).flatten, by rw [← List.flatten_append, List.take_append_drop],
      ⟨ws.take n, by simp; omega, h1, rfl⟩, ⟨ws.drop n, by simp; omega, h2, rfl⟩⟩

/-- **`a{n,}`**: at least `n` pieces each matched by `a`. -/
theorem boundedRe_none_iff (a : Re) (n : Nat) (s : Bytes) :
    Matches (boundedRe a n none) s ↔
      ∃ ws : List Bytes, n ≤ ws.length ∧ (∀ w ∈ ws, Matches a w) ∧ s = ws.flatten := by
  simp only [boundedRe, seq_iff, repeatRe_iff, star_iff]
  constructor
  · rintro ⟨s1, t, rfl, ⟨ws1, hl1, hws1, rfl⟩, ⟨ws2, hws2, rfl⟩⟩
    exact ⟨ws1 ++ ws2, by simp; omega, allMatch_append.mpr ⟨hws1, hws2⟩, by simp⟩
  · rintro ⟨ws, hn, hws, rfl⟩
    have hws' : ∀ w ∈ ws.take n ++ ws.drop n, Matches a w := by rw [List.take_append_drop]; exact hws
    obtain ⟨h1, h2⟩ := allMatch_append.mp hws'
    exact ⟨(ws.take n).flatten, (ws.drop n).flatten, by rw [← List.flatten_append, List.take_append_drop],
      ⟨ws.take n, by simp; omega, h1, rfl⟩, ⟨ws.drop n, h2, rfl⟩⟩

/-! ## Byte classes -/

theorem u8_forall {P : UInt8 → Prop} (h : ∀ n, n < 256 → P n.toUInt8) (x : UInt8) : P x := by
  have := h x.toNat x.toNat_lt
  simpa using this

theorem digitR_nat : ∀ n, n < 256 → CClass.mem ⟨false, digitR⟩ n.toUInt8 = isDigit n.toUInt8 := by
  decide +kernel
theorem wordR_nat : ∀ n, n < 256 →
    CClass.mem ⟨false, wordR⟩ n.toUInt8 = (isDigit n.toUInt8 || isAlpha n.toUInt8 || n.toUInt8 == 95) := by
  decide +kernel
theorem spaceR_nat : ∀ n, n < 256 →
    CClass.mem ⟨false, spaceR⟩ n.toUInt8 = (n.toUInt8 == 32 || (9 ≤ n.toUInt8 && n.toUInt8 ≤ 13)) := by
  decide +kernel

/-- `\d` is exactly the ASCII digits. -/
theorem digitR_mem (x : UInt8) : CClass.mem ⟨false, digitR⟩ x = isDigit x := u8_forall (P := fun x => CClass.mem ⟨false, digitR⟩ x = isDigit x) digitR_nat x
/-- `\w` is exactly ASCII letters, digits and `_`. -/
theorem wordR_mem (x : UInt8) : CClass.mem ⟨false, wordR⟩ x = (isDigit x || isAlpha x || x == 95) :=
  u8_forall (P := fun x => CClass.mem ⟨false, wordR⟩ x = (isDigit x || isAlpha x || x == 95)) wordR_nat x
/-- `\s` is exactly space, TAB, LF, VT, FF, CR (PCRE2's `\s`). -/
theorem spaceR_mem (x : UInt8) : CClass.mem ⟨false, spaceR⟩ x = (x == 32 || (9 ≤ x && x ≤ 13)) :=
  u8_forall (P := fun x => CClass.mem ⟨false, spaceR⟩ x = (x == 32 || (9 ≤ x && x ≤ 13))) spaceR_nat x

/-- The POSIX classes, each with its ASCII definition (PCRE2 without UCP). -/
def posixSpec (name : Bytes) (x : UInt8) : Bool :=
  if name == b!"alpha" then isAlpha x
  else if name == b!"digit" then isDigit x
  else if name == b!"alnum" then isAlpha x || isDigit x
  else if name == b!"upper" then isUpper x
  else if name == b!"lower" then isLowerA x
  else if name == b!"space" then x == 32 || (9 ≤ x && x ≤ 13)
  else if name == b!"blank" then x == 32 || x == 9
  else if name == b!"punct" then 33 ≤ x && x ≤ 126 && !(isAlpha x || isDigit x)
  else if name == b!"xdigit" then isDigit x || (65 ≤ x && x ≤ 70) || (97 ≤ x && x ≤ 102)
  else if name == b!"word" then isAlpha x || isDigit x || x == 95
  else if name == b!"cntrl" then x < 32 || x == 127
  else if name == b!"graph" then 33 ≤ x && x ≤ 126
  else if name == b!"print" then 32 ≤ x && x ≤ 126
  else if name == b!"ascii" then x < 128
  else false

def posixNames : List Bytes :=
  [b!"alpha", b!"digit", b!"alnum", b!"upper", b!"lower", b!"space", b!"blank", b!"punct",
   b!"xdigit", b!"word", b!"cntrl", b!"graph", b!"print", b!"ascii"]

theorem posix_nat : ∀ name ∈ posixNames, ∃ rs, posixClass name = some rs ∧
    ∀ n, n < 256 → CClass.mem ⟨false, rs⟩ n.toUInt8 = posixSpec name n.toUInt8 := by
  decide +kernel

/-- **Every POSIX class `[:name:]` we accept is its ASCII definition** (`posixSpec`), and no other
name is accepted. -/
theorem posixClass_spec (name : Bytes) :
    (name ∈ posixNames → ∃ rs, posixClass name = some rs ∧
      ∀ x, CClass.mem ⟨false, rs⟩ x = posixSpec name x) ∧
    (name ∉ posixNames → posixClass name = none) := by
  constructor
  · intro h
    obtain ⟨rs, hrs, hm⟩ := posix_nat name h
    exact ⟨rs, hrs, u8_forall hm⟩
  · intro h
    simp only [posixNames, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
    simp [posixClass, h]

end LeanNginx.Proofs
