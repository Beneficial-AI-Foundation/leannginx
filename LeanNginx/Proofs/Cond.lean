import LeanNginx.Proofs.Core
/-! Lemmas for `LeanNginx/SpecCond.lean`: the calendar arithmetic behind `parseHttpDate` (the
inverse of Hinnant's `civil_from_days`) and the digits `httpDate` writes. -/

namespace LeanNginx.Proofs
open LeanNginx

/-! ## Calendar arithmetic -/

/-- Within one 400-year era, the year `yoeOf` finds starts no later than the day, the day of the
year is at most 365, and there are at most 400 years. The quotient by 1460 is the delicate part;
it is computed from the decomposition into centuries and four-year cycles. -/
theorem yoe_facts (doe : Nat) (h : doe < 146097) :
    365 * yoeOf doe + yoeOf doe / 4 - yoeOf doe / 100 ≤ doe ∧
      doe - (365 * yoeOf doe + yoeOf doe / 4 - yoeOf doe / 100) ≤ 365 ∧ yoeOf doe ≤ 399 := by
  have hy : yoeOf doe = (doe - doe / 1460 + doe / 36524 - doe / 146096) / 365 := rfl
  generalize yoeOf doe = yoe at hy ⊢
  by_cases hlast : doe = 146096
  · subst hlast hy; decide
  obtain ⟨c, q, s, hd, hq, hs, hc, hqs⟩ : ∃ c q s, doe = 36524 * c + 1461 * q + s ∧ q ≤ 24 ∧
      s ≤ 1460 ∧ c ≤ 3 ∧ 1461 * q + s < 36524 :=
    ⟨doe / 36524, doe % 36524 / 1461, doe % 36524 % 1461, by omega, by omega, by omega, by omega,
      by omega⟩
  have hC : doe / 36524 = c := by omega
  have hF : doe / 146096 = 0 := by omega
  obtain ⟨b, hb, hb1, hb2, hb3⟩ : ∃ b, doe / 1460 = 25 * c + q + b ∧ b ≤ 1 ∧ (s = 1460 → b = 1) ∧
      (b = 1 → 1 ≤ s) :=
    ⟨doe / 1460 - (25 * c + q), by omega, by omega, by omega, by omega⟩
  have hk : (s - b) / 365 ≤ 3 := by omega
  have hY : yoe = 100 * c + 4 * q + (s - b) / 365 := by
    rw [hy, hC, hF, hb, hd]
    omega
  generalize hK : (s - b) / 365 = k at hY hk
  have h4 : yoe / 4 = 25 * c + q := by omega
  have h100 : yoe / 100 = c := by omega
  rw [h4, h100]
  omega

/-- **`zOfCivil` inverts `civilZ`**: the day number of the calendar date of day `z` is `z`. -/
theorem zOfCivil_civilZ (z : Nat) : zOfCivil (civilZ z).1 (civilZ z).2.1 (civilZ z).2.2 = z := by
  obtain ⟨era, doe, hz, he, hera, hdoe⟩ : ∃ era doe, z = era * 146097 + doe ∧ doe < 146097 ∧
      z / 146097 = era ∧ z - era * 146097 = doe :=
    ⟨z / 146097, z - z / 146097 * 146097, by omega, by omega, rfl, rfl⟩
  simp only [civilZ, zOfCivil, hera, hdoe]
  obtain ⟨h1, h2, h3⟩ := yoe_facts doe he
  obtain ⟨yoe, hy⟩ : ∃ yoe, yoeOf doe = yoe := ⟨_, rfl⟩
  rw [hy] at h1 h2 h3 ⊢
  have hmp : mpOf (doe - (365 * yoe + yoe / 4 - yoe / 100)) ≤ 11 := by simp only [mpOf]; omega
  have hmp2 : (153 * mpOf (doe - (365 * yoe + yoe / 4 - yoe / 100)) + 2) / 5 ≤
      doe - (365 * yoe + yoe / 4 - yoe / 100) := by
    simp only [mpOf]; omega
  obtain ⟨mp, hm⟩ : ∃ mp, mpOf (doe - (365 * yoe + yoe / 4 - yoe / 100)) = mp := ⟨_, rfl⟩
  rw [hm] at hmp hmp2 ⊢
  have hq0 : (yoe + era * 400 + 0) / 400 = era := by omega
  have hq1 : (yoe + era * 400 + 1 - 1) / 400 = era := by omega
  have hs0 : yoe + era * 400 + 0 - era * 400 = yoe := by omega
  have hs1 : yoe + era * 400 + 1 - 1 - era * 400 = yoe := by omega
  split <;> split <;> split <;> simp only [hq0, hq1, hs0, hs1] <;> omega

/-- `civil` (days since 1970-01-01) is `civilZ` shifted to 0000-03-01. -/
theorem civil_eq_civilZ (days : Nat) : civil days = civilZ (days + 719468) := rfl

/-! ## The digits of `httpDate` -/

theorem digitVal_digit : ∀ k, k < 10 → digitVal? (48 + k).toUInt8 = some k := by decide

theorem num2_digits (n : Nat) (h : n < 100) :
    num2? (48 + n / 10).toUInt8 (48 + n % 10).toUInt8 = some n := by
  simp only [num2?, digitVal_digit (n / 10) (by omega), digitVal_digit (n % 10) (by omega),
    Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq]
  omega

theorem pad2_eq (n : Nat) (h : n < 100) : pad2 n = [(48 + n / 10).toUInt8, (48 + n % 10).toUInt8] := by
  unfold pad2
  split
  · rw [decDigits_small n (by omega)]
    have : n / 10 = 0 := by omega
    rw [this]; rfl
  · rw [decDigits_step n (by omega), decDigits_small (n / 10) (by omega)]
    have : n / 10 % 10 = n / 10 := by omega
    rw [this]; rfl

theorem decDigits_four (y : Nat) (h1 : 1000 ≤ y) (h2 : y < 10000) :
    decDigits y = [(48 + y / 1000).toUInt8, (48 + y / 100 % 10).toUInt8, (48 + y / 10 % 10).toUInt8,
      (48 + y % 10).toUInt8] := by
  rw [decDigits_step y (by omega), decDigits_step (y / 10) (by omega),
    decDigits_step (y / 10 / 10) (by omega), decDigits_small (y / 10 / 10 / 10) (by omega)]
  have e1 : y / 10 / 10 / 10 % 10 = y / 1000 := by omega
  have e2 : y / 10 / 10 % 10 = y / 100 % 10 := by omega
  rw [e1, e2]; rfl

theorem num4_digits (y : Nat) (h2 : y < 10000) :
    num4? (48 + y / 1000).toUInt8 (48 + y / 100 % 10).toUInt8 (48 + y / 10 % 10).toUInt8
      (48 + y % 10).toUInt8 = some y := by
  have a := num2_digits (y / 100) (by omega)
  have b := num2_digits (y % 100) (by omega)
  have e1 : y / 100 / 10 = y / 1000 := by omega
  have e2 : y % 100 / 10 = y / 10 % 10 := by omega
  have e3 : y % 100 % 10 = y % 10 := by omega
  rw [e1] at a
  rw [e2, e3] at b
  simp only [num4?, a, b, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq]
  omega

theorem dayNames_shape : ∀ i, i < 7 →
    (dayNames.getD i []).length = 3 ∧ dayNames.contains (dayNames.getD i []) = true := by decide

theorem monthNames_shape' : ∀ m, m < 12 →
    (monthNames.getD m []).length = 3 ∧ monthNum? (monthNames.getD m []) = some (m + 1) := by
  decide

theorem monthNames_shape (m : Nat) (h1 : 1 ≤ m) (h2 : m ≤ 12) :
    (monthNames.getD (m - 1) []).length = 3 ∧ monthNum? (monthNames.getD (m - 1) []) = some m := by
  have := monthNames_shape' (m - 1) (by omega)
  rwa [Nat.sub_add_cancel h1] at this

theorem length3 (l : Bytes) (h : l.length = 3) : ∃ a b c, l = [a, b, c] := by
  match l, h with
  | [a, b, c], _ => exact ⟨a, b, c, rfl⟩

/-- **Every date this server writes reads back as its instant** (IMF-fixdate, RFC 9110 §5.6.7),
for every time from 1970 to the end of year 9999. -/
theorem parseImfDate_httpDate (t : Int) (h0 : 0 ≤ t) (h1 : t < 253402300800) :
    parseImfDate (httpDate t) = some t := by
  have hs : t.toNat < 253402300800 := by omega
  have hc := civil_bounds (t.toNat / 86400) (by omega)
  have hz := zOfCivil_civilZ (t.toNat / 86400 + 719468)
  rw [← civil_eq_civilZ] at hz
  unfold httpDate
  simp only
  generalize hcv : civil (t.toNat / 86400) = cv at hc hz
  obtain ⟨y, m, d⟩ := cv
  simp only at hc hz ⊢
  obtain ⟨hm1, hm2, hd1, hd2, hy1, hy2⟩ := hc
  obtain ⟨hdl, hdc⟩ := dayNames_shape ((t.toNat / 86400 + 4) % 7) (Nat.mod_lt _ (by decide))
  obtain ⟨hml, hmn⟩ := monthNames_shape m hm1 hm2
  obtain ⟨a, b, c, hdn⟩ := length3 _ hdl
  obtain ⟨m1, m2, m3, hmn'⟩ := length3 _ hml
  rw [hdn] at hdc ⊢
  rw [hmn'] at hmn ⊢
  rw [pad2_eq d (by omega), decDigits_four y (by omega) (by omega),
    pad2_eq (t.toNat % 86400 / 3600) (by omega), pad2_eq (t.toNat % 86400 % 3600 / 60) (by omega),
    pad2_eq (t.toNat % 86400 % 60) (by omega)]
  simp only [List.cons_append, List.nil_append, parseImfDate, hdc, if_true]
  simp only [num2_digits d (by omega), hmn, num4_digits y (by omega), instantAt,
    num2_digits (t.toNat % 86400 / 3600) (by omega), num2_digits (t.toNat % 86400 % 3600 / 60) (by omega),
    num2_digits (t.toNat % 86400 % 60) (by omega), Option.bind_eq_bind, Option.bind_some,
    Option.pure_def]
  unfold instantOf
  rw [if_pos (by omega), hz]
  have hcz : civilZ (t.toNat / 86400 + 719468) = (y, m, d) := by rw [← civil_eq_civilZ, hcv]
  simp only [hcz, if_true, Option.some.injEq]
  omega

end LeanNginx.Proofs
