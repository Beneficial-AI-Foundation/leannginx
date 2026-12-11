import LeanNginx.Proofs.Misc
/-! Lemmas for what reaches a request line: the bytes of request targets, of queries built by
variable expansion, and of the target sent to a `proxy_pass` upstream. -/

set_option linter.unusedSimpArgs false

namespace LeanNginx.Proofs
open LeanNginx

/-- A byte property checked on all 256 values carries over to every `UInt8`. -/
theorem byte_of_nat (P : UInt8 → Bool) (h : ∀ n, n < 256 → P n.toUInt8 = true) (c : UInt8) :
    P c = true := by
  have := h c.toNat c.toNat_lt
  simpa using this

theorem hexUpper_targetOk : ∀ n, n < 16 → targetByteOk (hexUpper n) = true := by decide +kernel

theorem targetOk_of_pathSafe_nat : ∀ n, n < 256 →
    (pathSafeByte n.toUInt8 || n.toUInt8 == 37 || isAlpha n.toUInt8 || isDigit n.toUInt8 ||
      proxySafeByte n.toUInt8 || n.toUInt8 == 63) = true → targetByteOk n.toUInt8 = true := by
  decide +kernel

/-- Bytes produced by the path encoders, `%` and `?` are all allowed in a request target. -/
theorem targetOk_of_encoded (c : UInt8)
    (h : pathSafeByte c = true ∨ c = 37 ∨ isAlpha c = true ∨ isDigit c = true ∨
      proxySafeByte c = true ∨ c = 63) : targetByteOk c = true := by
  have key := byte_of_nat (fun c => !(pathSafeByte c || c == 37 || isAlpha c || isDigit c ||
      proxySafeByte c || c == 63) || targetByteOk c)
    (fun n hn => by
      have := targetOk_of_pathSafe_nat n hn
      cases hb : (pathSafeByte n.toUInt8 || n.toUInt8 == 37 || isAlpha n.toUInt8 ||
          isDigit n.toUInt8 || proxySafeByte n.toUInt8 || n.toUInt8 == 63) <;> simp_all) c
  rcases h with h | h | h | h | h | h <;> simp_all

theorem encodeTargetBytes_ok : ∀ b, ∀ c ∈ encodeTargetBytes b, targetByteOk c = true
  | [] => by simp [encodeTargetBytes]
  | c :: rest => by
    have ih := encodeTargetBytes_ok rest
    unfold encodeTargetBytes
    split
    · rename_i hs
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hs
      · exact ih x hx
    · intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | rfl | rfl | hx
      · decide
      · exact hexUpper_targetOk _ (by have := c.toNat_lt; omega)
      · exact hexUpper_targetOk _ (Nat.mod_lt _ (by decide))
      · exact ih x hx

/-- `encodeTargetBytes` changes nothing in a string that a request target may already carry. -/
theorem encodeTargetBytes_id : ∀ b, (∀ c ∈ b, targetByteOk c = true) → encodeTargetBytes b = b
  | [] => fun _ => rfl
  | c :: rest => fun h => by
    simp only [encodeTargetBytes, h c List.mem_cons_self, ite_true,
      encodeTargetBytes_id rest (fun x hx => h x (List.mem_cons_of_mem _ hx))]

theorem splitAuthority_snd_sub (b r : Bytes) (h : (splitAuthority b).2 = some r) :
    ∀ c ∈ r, c ∈ b := by
  intro c hc
  have hd : ∀ x ∈ b.drop (b.takeWhile (fun c => c != 47 && c != 63)).length, x ∈ b :=
    fun x hx => List.mem_of_mem_drop hx
  unfold splitAuthority at h
  simp only at h
  split at h
  · rename_i x heq
    simp at h; subst h
    rw [heq] at hd; exact hd c (List.mem_cons_of_mem _ hc)
  · simp at h
  · simp at h; subst h
    exact hd c hc

theorem splitFirst_snd_sub (sep : UInt8) : ∀ b r, (splitFirst sep b).2 = some r → ∀ c ∈ r, c ∈ b
  | [] => by simp [splitFirst]
  | x :: rest => by
    intro r hr c hc
    simp only [splitFirst] at hr
    split at hr
    · simp only [Option.some.injEq] at hr
      subst hr
      exact List.mem_cons_of_mem _ hc
    · exact List.mem_cons_of_mem _ (splitFirst_snd_sub sep rest r hr c hc)

/-- The query of an internal-redirect target never carries a byte a request target may not. -/
theorem internalTarget_query_ok' (u : Bytes) (np : NPath) (q : Bytes)
    (h : internalTarget u = some (np, some q)) : ∀ c ∈ q, targetByteOk c = true := by
  unfold internalTarget at h
  split at h
  rename_i p q' _
  cases hn : normalizeDecoded p with
  | none => simp [hn] at h
  | some np' =>
    simp only [hn, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨_, hq⟩ := h
    cases q' with
    | none => simp at hq
    | some q'' =>
      simp only [Option.map_some, Option.some.injEq] at hq
      subst hq
      exact encodeTargetBytes_ok q''

/-- What follows an absolute-form target's scheme is part of the target. -/
theorem absoluteRest_sub (t rest : Bytes) (h : absoluteRest t = some rest) : ∀ c ∈ rest, c ∈ t := by
  unfold absoluteRest at h
  split at h
  · cases h; exact fun c hc => List.mem_of_mem_drop hc
  · split at h
    · cases h; exact fun c hc => List.mem_of_mem_drop hc
    · cases h

theorem parseTarget_query_ok (t : Bytes) (th : Option Bytes) (p q : Bytes)
    (h : parseTarget t = .ok (th, p, some q)) : ∀ c ∈ q, targetByteOk c = true := by
  unfold parseTarget at h
  split at h
  · simp at h
  · split at h
    · simp at h
    · rename_i _ hall
      simp only [Bool.not_eq_true', Bool.not_eq_false] at hall
      have hall' : ∀ c ∈ t, targetByteOk c = true := by simpa using hall
      split at h
      · simp only [splitTarget, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨_, _, hq⟩ := h
        exact fun c hc => hall' c (splitFirst_snd_sub 63 _ q hq c hc)
      · split at h
        · rename_i rest hrest
          have hsub : ∀ c ∈ rest, c ∈ t := absoluteRest_sub t rest hrest
          generalize hs : splitAuthority rest = sp at h
          obtain ⟨auth, path?⟩ := sp
          simp only [splitTarget] at h
          generalize hs2 : splitFirst 63 (47 :: path?.getD []) = sp2 at h
          obtain ⟨p', q'⟩ := sp2
          simp only at h
          split at h
          · simp only [Except.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨_, _, hq⟩ := h
            subst hq
            intro c hc
            have h1 := splitFirst_snd_sub 63 _ q (by rw [hs2]) c hc
            rcases List.mem_cons.mp h1 with rfl | h2
            · decide
            · cases hp : path? with
              | none => simp [hp] at h2
              | some r =>
                rw [hp] at h2
                exact hall' c (hsub c
                  (splitAuthority_snd_sub _ r (by rw [hs]; simp [hp]) c (by simpa using h2)))
          · simp at h
        · simp at h

/-- Every query an accepted request carries is made of request-target bytes. -/
theorem parseRequest_query_ok' (head : Bytes) (r : Request) (q : Bytes)
    (h : parseRequest head = .ok r) (hq : r.query = some q) : ∀ c ∈ q, targetByteOk c = true := by
  unfold parseRequest at h
  repeat' (first | split at h | (simp at h; done) | cases h)
  simp only at hq
  subst hq
  exact parseTarget_query_ok _ _ _ _ (by assumption)

end LeanNginx.Proofs
