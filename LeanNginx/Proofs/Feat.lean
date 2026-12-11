import LeanNginx.Proofs.Cond
import LeanNginx.Proofs.Chunked
import LeanNginx.Proofs.Loop
import LeanNginx.Proofs.Auth
import LeanNginx.Multipart
import LeanNginx.SpecRfc
/-! Lemmas for `LeanNginx/SpecFeat.lean`: entity-tag lists, the obsolete date formats, byte-range
sets, multipart bodies and the chunked relay. -/

namespace LeanNginx.Proofs
open LeanNginx

/-! ## Byte ranges -/

theorem isDigit_not_ws_nat : ∀ n, n < 256 → isDigit n.toUInt8 = true → isWS n.toUInt8 = false := by
  decide +kernel

theorem isDigit_not_ws (c : UInt8) (h : isDigit c = true) : isWS c = false := by
  have := isDigit_not_ws_nat c.toNat c.toNat_lt (by simpa using h)
  simpa using this

/-- `bytes=first-last` with digits on both sides reads as one span, or as an invalid set when
`last < first`. -/
theorem rangeSpecs_first_last (a b : Bytes) (s e : Nat) (ha : parseNat? a = some s)
    (hb : parseNat? b = some e) :
    rangeSpecs (b!"bytes=" ++ a ++ 45 :: b) = some (if e < s then none else some [.span s e]) := by
  obtain ⟨hane, hadig⟩ := parseNat_digits a s ha
  obtain ⟨hbne, hbdig⟩ := parseNat_digits b e hb
  have hsep : (45 : UInt8) ∉ a := fun hm => (isDigit_ne _ (hadig _ hm)).2 rfl
  have hnc : (44 : UInt8) ∉ a ++ 45 :: b := by
    intro hx
    rcases List.mem_append.mp hx with hm | hm
    · exact (isDigit_ne _ (hadig _ hm)).1 rfl
    · rcases List.mem_cons.mp hm with e | hm
      · cases e
      · exact (isDigit_ne _ (hbdig _ hm)).1 rfl
  have hae : a.isEmpty = false := by cases a <;> simp_all
  have hbe : b.isEmpty = false := by cases b <;> simp_all
  have htrim : trimWS (a ++ 45 :: b) = a ++ 45 :: b := by
    apply trimWS_id
    · intro c hc
      obtain ⟨x, xs, rfl⟩ := List.exists_cons_of_ne_nil hane
      simp only [List.cons_append, List.head?_cons, Option.some.injEq] at hc
      subst hc
      exact isDigit_not_ws _ (hadig _ List.mem_cons_self)
    · intro c hc
      have : (a ++ 45 :: b).getLast? = b.getLast? := by
        rw [show a ++ 45 :: b = (a ++ [45]) ++ b by simp, List.getLast?_append]
        obtain ⟨y, ys, rfl⟩ := List.exists_cons_of_ne_nil hbne
        cases h : (y :: ys).getLast? with
        | none => simp at h
        | some z => rfl
      rw [this] at hc
      exact isDigit_not_ws _ (hbdig _ (List.mem_of_getLast? hc))
  have hsplit : b!"bytes=" ++ a ++ 45 :: b = b!"bytes" ++ 61 :: (a ++ 45 :: b) := by simp
  unfold rangeSpecs
  rw [hsplit, splitFirst_append 61 _ _ (by decide)]
  simp only
  rw [if_pos (by decide)]
  simp only [Spec.splitOnByte_single_r 44 _ hnc, List.map_cons, List.map_nil, htrim]
  by_cases h : e < s <;>
    simp [h, List.mapM_cons, List.mapM_nil, parseByteSpec, splitFirst_app 45 a b hsep, hae, ha, hbe, hb]

/-! ## Multipart bodies -/

/-- A part that contains `p` as consecutive bytes is found by `occursIn`. -/
theorem occursIn_append (p b : Bytes) : ∀ a : Bytes, occursIn p (a ++ p ++ b) = true
  | [] => by
    cases p with
    | nil => cases b <;> simp [occursIn, List.isPrefixOf]
    | cons x xs =>
      simp only [List.nil_append, List.cons_append, occursIn, Bool.or_eq_true]
      left
      exact List.isPrefixOf_iff_prefix.mpr ⟨b, rfl⟩
  | c :: a => by
    simp only [List.cons_append, List.append_assoc, occursIn, Bool.or_eq_true]
    right
    simpa [List.append_assoc] using occursIn_append p b a

theorem pickBoundary_free (encs : List Bytes) : ∀ fuel k0 k, pickBoundary encs fuel k0 = some k →
    ∀ e ∈ encs, occursIn (dashB (boundaryOf k)) e = false
  | 0, _, _, h => by simp [pickBoundary] at h
  | fuel + 1, k0, k, h => by
    simp only [pickBoundary] at h
    split at h
    · exact pickBoundary_free encs fuel (k0 + 1) k h
    · rename_i hn
      cases h
      intro e he
      simp only [List.any_eq_true, not_exists, not_and, Bool.not_eq_true] at hn
      exact hn e he

/-! ## `nginx -t` warnings -/

theorem configWarnings_top : ∀ (ds : List Directive) (d : Directive), d ∈ ds →
    d.name ∈ ignoredDirectives → ignoredWarning d.name ∈ configWarnings ds
  | [], _, h, _ => by cases h
  | .mk n args b :: rest, d, hd, hn => by
    rcases List.mem_cons.mp hd with rfl | hd
    · have : ignoredDirectives.contains n = true := List.contains_iff_mem.mpr hn
      rw [configWarnings.eq_def]; dsimp only; rw [if_pos this]
      simp [Directive.name]
    · rw [configWarnings.eq_def]; dsimp only
      simp only [List.mem_append]
      exact Or.inr (configWarnings_top rest d hd hn)

theorem configWarnings_block : ∀ (ds : List Directive) (d : Directive) (body : List Directive),
    d ∈ ds → d.block = some body →
    (d.name = b!"http" ∨ d.name = b!"server" ∨ d.name = b!"location") →
    ∀ w ∈ configWarnings body, w ∈ configWarnings ds
  | [], _, _, h, _, _ => by cases h
  | .mk n args b :: rest, d, body, hd, hb, hn => by
    intro w hw
    rcases List.mem_cons.mp hd with rfl | hd
    · simp only [Directive.block, Directive.name] at hb hn
      subst hb
      have : (n == b!"http" || n == b!"server" || n == b!"location") = true := by
        rcases hn with rfl | rfl | rfl <;> decide
      rw [configWarnings.eq_def]; dsimp only
      simp only [this, ite_true, List.mem_append]
      exact Or.inl (Or.inr hw)
    · rw [configWarnings.eq_def]; dsimp only
      simp only [List.mem_append]
      exact Or.inr (configWarnings_block rest d body hd hb hn w hw)

end LeanNginx.Proofs
