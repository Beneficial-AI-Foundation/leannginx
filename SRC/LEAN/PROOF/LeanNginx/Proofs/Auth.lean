import CODE.LeanNginx.Auth
import PROOF.LeanNginx.Proofs.Misc
import PROOF.LeanNginx.Proofs.Wire
/-! Lemmas for `auth_basic`: base64, the user file, stored-hash parsing, the access check. -/

namespace LeanNginx.Proofs
open LeanNginx

/-! ## Base64 -/

theorem b64Char_val : ∀ k, k < 64 → b64Val (b64Char k) = some k := by decide +kernel

theorem b64Char_ne_pad : ∀ k, k < 64 → b64Char k ≠ 61 := by decide +kernel

/-- The 6-bit digits `b64Encode` writes, before padding. -/
def b64Digits : Bytes → List Nat
  | x :: y :: z :: r =>
    let n := x.toNat * 65536 + y.toNat * 256 + z.toNat
    [n / 262144, n / 4096 % 64, n / 64 % 64, n % 64] ++ b64Digits r
  | [x, y] =>
    let n := x.toNat * 65536 + y.toNat * 256
    [n / 262144, n / 4096 % 64, n / 64 % 64]
  | [x] =>
    let n := x.toNat * 65536
    [n / 262144, n / 4096 % 64]
  | [] => []

def b64PadLen : Bytes → Nat
  | _ :: _ :: _ :: r => b64PadLen r
  | [_, _] => 1
  | [_] => 2
  | [] => 0

theorem b64Encode_split : ∀ s : Bytes,
    b64Encode s = (b64Digits s).map b64Char ++ List.replicate (b64PadLen s) 61
  | x :: y :: z :: r => by
    simp only [b64Encode, b64Digits, b64PadLen, List.map_append, List.append_assoc]
    rw [b64Encode_split r]; rfl
  | [x, y] => by simp [b64Encode, b64Digits, b64PadLen]
  | [x] => by simp [b64Encode, b64Digits, b64PadLen]
  | [] => by simp [b64Encode, b64Digits, b64PadLen]

theorem b64Digits_lt : ∀ s : Bytes, ∀ d ∈ b64Digits s, d < 64
  | x :: y :: z :: r => by
    intro d hd
    simp only [b64Digits, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hd
    have hx := x.toNat_lt; have hy := y.toNat_lt; have hz := z.toNat_lt
    rcases hd with ((h | h | h | h) | h)
    all_goals first | (subst h; omega) | exact b64Digits_lt r d h
  | [x, y] => by
    intro d hd
    simp only [b64Digits, List.mem_cons, List.not_mem_nil, or_false] at hd
    have hx := x.toNat_lt; have hy := y.toNat_lt
    rcases hd with h | h | h <;> (subst h; omega)
  | [x] => by
    intro d hd
    simp only [b64Digits, List.mem_cons, List.not_mem_nil, or_false] at hd
    have hx := x.toNat_lt
    rcases hd with h | h <;> (subst h; omega)
  | [] => by simp [b64Digits]

theorem strip_pad (l : Bytes) (n : Nat) (h : ∀ c ∈ l, c ≠ 61) :
    ((l ++ List.replicate n 61).reverse.dropWhile (· == 61)).reverse = l := by
  rw [List.reverse_append, List.reverse_replicate]
  have hd : ∀ m, (List.replicate m (61 : UInt8) ++ l.reverse).dropWhile (· == 61) = l.reverse := by
    intro m
    induction m with
    | zero =>
      simp only [List.replicate_zero, List.nil_append]
      cases hl : l.reverse with
      | nil => rfl
      | cons c t =>
        have hc : c ∈ l := by rw [← List.mem_reverse, hl]; exact List.mem_cons_self
        simp [h c hc]
    | succ m ih => simpa [List.replicate_succ, List.dropWhile_cons] using ih
  rw [hd n, List.reverse_reverse]

theorem mapM_b64Val : ∀ ds : List Nat, (∀ d ∈ ds, d < 64) → (ds.map b64Char).mapM b64Val = some ds
  | [], _ => rfl
  | d :: ds, h => by
    simp only [List.map_cons, List.mapM_cons, b64Char_val d (h d List.mem_cons_self)]
    rw [mapM_b64Val ds (fun e he => h e (List.mem_cons_of_mem _ he))]
    rfl

theorem toUInt8_toNat (x : UInt8) : x.toNat.toUInt8 = x := by
  simp

theorem b64Groups_digits : ∀ s : Bytes, b64Groups (b64Digits s) = some s
  | x :: y :: z :: r => by
    have hx := x.toNat_lt; have hy := y.toNat_lt; have hz := z.toNat_lt
    simp only [b64Digits, List.cons_append, List.nil_append, b64Groups, b64Groups_digits r,
      Option.map_some]
    have h1 : ((x.toNat * 65536 + y.toNat * 256 + z.toNat) / 262144 * 262144 +
        (x.toNat * 65536 + y.toNat * 256 + z.toNat) / 4096 % 64 * 4096 +
        (x.toNat * 65536 + y.toNat * 256 + z.toNat) / 64 % 64 * 64 +
        (x.toNat * 65536 + y.toNat * 256 + z.toNat) % 64) =
        x.toNat * 65536 + y.toNat * 256 + z.toNat := by omega
    rw [h1]
    have e1 : (x.toNat * 65536 + y.toNat * 256 + z.toNat) / 65536 = x.toNat := by omega
    have e2 : (x.toNat * 65536 + y.toNat * 256 + z.toNat) / 256 % 256 = y.toNat := by omega
    have e3 : (x.toNat * 65536 + y.toNat * 256 + z.toNat) % 256 = z.toNat := by omega
    rw [e1, e2, e3]; simp
  | [x, y] => by
    have hx := x.toNat_lt; have hy := y.toNat_lt
    simp only [b64Digits, b64Groups]
    have h1 : (x.toNat * 65536 + y.toNat * 256) / 262144 * 262144 +
        (x.toNat * 65536 + y.toNat * 256) / 4096 % 64 * 4096 +
        (x.toNat * 65536 + y.toNat * 256) / 64 % 64 * 64 = x.toNat * 65536 + y.toNat * 256 := by
      omega
    rw [h1]
    have e1 : (x.toNat * 65536 + y.toNat * 256) / 65536 = x.toNat := by omega
    have e2 : (x.toNat * 65536 + y.toNat * 256) / 256 % 256 = y.toNat := by omega
    rw [e1, e2]; simp
  | [x] => by
    have hx := x.toNat_lt
    simp only [b64Digits, b64Groups]
    have h1 : ((x.toNat * 65536) / 262144 * 262144 + (x.toNat * 65536) / 4096 % 64 * 4096) / 65536
        = x.toNat := by omega
    rw [h1]; simp
  | [] => rfl

/-- **Base64 decoding inverts encoding**, for every byte string. -/
theorem b64Decode_encode (s : Bytes) : b64Decode (b64Encode s) = some s := by
  unfold b64Decode
  rw [b64Encode_split, strip_pad]
  · rw [mapM_b64Val _ (b64Digits_lt s)]
    exact b64Groups_digits s
  · intro c hc
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
    exact b64Char_ne_pad d (b64Digits_lt s d hd)

theorem b64Groups_mod_one : ∀ l : List Nat, l.length % 4 = 1 → b64Groups l = none
  | a :: b :: c :: d :: r, h => by
    simp only [List.length_cons] at h
    simp [b64Groups, b64Groups_mod_one r (by omega)]
  | [_, _, _], h => by simp at h
  | [_, _], h => by simp at h
  | [], h => by simp at h
  | [_], _ => rfl

theorem mapM_option_length {α β : Type} (f : α → Option β) :
    ∀ (l : List α) (r : List β), l.mapM f = some r → r.length = l.length
  | [], r, h => by simp at h; subst h; rfl
  | a :: l, r, h => by
    simp only [List.mapM_cons] at h
    cases hfa : f a with
    | none => simp [hfa] at h
    | some b =>
      cases hl : l.mapM f with
      | none => simp [hfa, hl] at h
      | some bs =>
        simp [hfa, hl] at h
        subst h
        simp [mapM_option_length f l bs hl]

/-- A base64 text whose length without the trailing `=` is 1 mod 4 never decodes. -/
theorem b64Decode_len_mod4 (s : Bytes) (h : (s.reverse.dropWhile (· == 61)).reverse.length % 4 = 1) :
    b64Decode s = none := by
  unfold b64Decode
  cases hm : ((s.reverse.dropWhile (· == 61)).reverse.mapM b64Val) with
  | none => rfl
  | some ds =>
    have := mapM_option_length b64Val _ ds hm
    simp only [Option.bind_some]
    exact b64Groups_mod_one ds (by omega)

/-! ## The `Authorization` header -/

theorem trimWS_id (l : Bytes) (hh : ∀ c, l.head? = some c → isWS c = false)
    (hl : ∀ c, l.getLast? = some c → isWS c = false) : trimWS l = l := by
  unfold trimWS
  have h1 : l.dropWhile isWS = l := by
    cases l with
    | nil => rfl
    | cons c t => simp [List.dropWhile_cons, hh c rfl]
  rw [h1]
  have h2 : l.reverse.dropWhile isWS = l.reverse := by
    cases hr : l.reverse with
    | nil => rfl
    | cons c t =>
      have : l.getLast? = some c := by rw [← List.head?_reverse, hr]; rfl
      simp [List.dropWhile_cons, hl c this]
  rw [h2, List.reverse_reverse]

theorem splitFirst_append (sep : UInt8) : ∀ (u p : Bytes), sep ∉ u →
    splitFirst sep (u ++ sep :: p) = (u, some p)
  | [], p, _ => by simp [splitFirst]
  | c :: u, p, h => by
    have hc : c ≠ sep := fun e => h (e ▸ List.mem_cons_self)
    have := splitFirst_append sep u p (fun hm => h (List.mem_cons_of_mem _ hm))
    simp [splitFirst, hc, this]

theorem b64Char_not_ws : ∀ k, k < 64 → isWS (b64Char k) = false := by decide +kernel

theorem b64Encode_not_ws (s : Bytes) : ∀ c ∈ b64Encode s, isWS c = false := by
  intro c hc
  rw [b64Encode_split] at hc
  rcases List.mem_append.mp hc with hc | hc
  · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
    exact b64Char_not_ws d (b64Digits_lt s d hd)
  · rw [(List.mem_replicate.mp hc).2]; rfl

/-! ## The user file -/

theorem splitOnByte_no_sep (sep : UInt8) : ∀ (b l : Bytes), l ∈ splitOnByte sep b → sep ∉ l
  | [], l, h => by simp [splitOnByte] at h; subst h; simp
  | c :: rest, l, h => by
    simp only [splitOnByte] at h
    split at h
    · rcases List.mem_cons.mp h with rfl | h
      · simp
      · exact splitOnByte_no_sep sep rest l h
    · rename_i hc
      have ih := splitOnByte_no_sep sep rest
      split at h
      · rename_i heq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        subst h
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        intro he; subst he; simp at hc
      · rename_i hd t heq
        rcases List.mem_cons.mp h with rfl | h
        · intro hm
          rcases List.mem_cons.mp hm with he | hm
          · subst he; simp at hc
          · exact ih hd (by rw [heq]; exact List.mem_cons_self) hm
        · exact ih l (by rw [heq]; exact List.mem_cons_of_mem _ h)

theorem mem_trimWS {c : UInt8} {b : Bytes} (h : c ∈ trimWS b) : c ∈ b := by
  unfold trimWS at h
  rw [List.mem_reverse] at h
  have h1 := List.dropWhile_subset _ h
  rw [List.mem_reverse] at h1
  exact List.dropWhile_subset _ h1

theorem mem_stripCR {c : UInt8} {b : Bytes} (h : c ∈ stripCR b) : c ∈ b := by
  unfold stripCR at h
  split at h
  · exact List.dropLast_subset _ h
  · exact h

/-- **No user name or stored hash read from a user file contains `:`, LF or CR**: each line is
one entry, and no field runs into the next. -/
theorem parseUsers_clean (f : Bytes) : ∀ e ∈ parseUsers f,
    (58 ∉ e.1 ∧ 10 ∉ e.1 ∧ 13 ∉ e.1) ∧ (58 ∉ e.2 ∧ 10 ∉ e.2 ∧ 13 ∉ e.2) := by
  intro e he
  unfold parseUsers at he
  obtain ⟨l, hl, he⟩ := List.mem_filterMap.mp he
  have hlf : (10 : UInt8) ∉ l := splitOnByte_no_sep 10 f l hl
  have hsub : ∀ c ∈ trimWS (stripCR l), c ≠ 10 := by
    intro c hc h; subst h; exact hlf (mem_stripCR (mem_trimWS hc))
  simp only at he
  split at he
  · simp at he
  · split at he
    · rename_i u rest hsp
      split at he
      · simp at he
      · rename_i hcr
        simp only [Option.some.injEq] at he
        subst he
        have hu : ∀ c ∈ u, c ∈ trimWS (stripCR l) := by
          intro c hc; have := splitFirst_fst_sub 58 (trimWS (stripCR l)) c; rw [hsp] at this
          exact this hc
        have hr : ∀ c ∈ rest, c ∈ trimWS (stripCR l) := by
          intro c hc; exact splitFirst_snd_sub 58 _ rest (by rw [hsp]) c hc
        refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
        · have := splitFirst_fst_no_sep 58 (trimWS (stripCR l)); rw [hsp] at this; exact this
        · intro h; exact hsub 10 (hu 10 h) rfl
        · intro h; simp at hcr; exact hcr h
        · intro h
          exact splitFirst_fst_no_sep 58 rest (List.takeWhile_subset _ h)
        · intro h
          exact hsub 10 (hr 10 (splitFirst_fst_sub 58 rest 10 (List.takeWhile_subset _ h))) rfl
        · intro h
          have := List.all_eq_true.mp (List.all_takeWhile (p := (· != (13 : UInt8)))
            (l := (splitFirst 58 rest).1)) 13 h
          simp at this
    · simp at he

/-! ## Stored hashes -/

/-- **Only stored hashes glibc could have written are used**: rounds in 1000‥999999999 and a salt
of at most 16 bytes. -/
theorem parseCrypt5_bounds (h : Bytes) (r : Nat) (s e : Bytes) (hp : parseCrypt5 h = some (r, s, e)) :
    1000 ≤ r ∧ r ≤ 999999999 ∧ s.length ≤ 16 := by
  unfold parseCrypt5 at hp
  split at hp
  · split at hp
    · rename_i hb
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
      split at hp
      · split at hp
        · rename_i hc
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
          simp only [Option.some.injEq, Prod.mk.injEq] at hp
          obtain ⟨rfl, rfl, rfl⟩ := hp
          exact ⟨hc.1.1, hc.1.2, hb.2⟩
        · simp at hp
      · simp at hp
    · simp at hp
  · split at hp
    · simp only [Option.some.injEq, Prod.mk.injEq] at hp
      obtain ⟨rfl, rfl, rfl⟩ := hp
      exact ⟨by decide, by decide, by assumption⟩
    · simp at hp
  · simp at hp

/-! ## The access check -/

/-- **Completeness of `basicOk`**: a header that decodes to a user and password, where the first
user-file entry for that user has a hash the password verifies against, is accepted. -/
theorem basicOk_complete (users : List (Bytes × Bytes)) (v u p h : Bytes)
    (hc : basicCreds v = some (u, p)) (hf : users.find? (·.1 == u) = some (u, h))
    (hv : verifyCrypt h p = true) : basicOk users (some v) = true := by
  simp [basicOk, hc, hf, hv]

/-- `find?` for the first entry of `u`: `(u, h)` is in the list and no earlier entry has name `u`. -/
theorem find_first_iff (users : List (Bytes × Bytes)) (u h : Bytes) :
    users.find? (·.1 == u) = some (u, h) ↔
      ∃ pre post, users = pre ++ (u, h) :: post ∧ ∀ e ∈ pre, e.1 ≠ u := by
  induction users with
  | nil => simp
  | cons e rest ih =>
    by_cases he : e.1 = u
    · simp only [List.find?_cons, he, beq_self_eq_true, Option.some.injEq]
      constructor
      · intro heq; subst heq; exact ⟨[], rest, rfl, by simp⟩
      · rintro ⟨pre, post, hl, hpre⟩
        cases pre with
        | nil => simp at hl; exact hl.1
        | cons x pre' =>
          simp only [List.cons_append, List.cons.injEq] at hl
          obtain ⟨rfl, _⟩ := hl
          exact absurd he (hpre _ List.mem_cons_self)
    · have hb : (e.1 == u) = false := by simp [he]
      simp only [List.find?_cons, hb]
      rw [ih]
      constructor
      · rintro ⟨pre, post, hl, hpre⟩
        refine ⟨e :: pre, post, by simp [hl], ?_⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact he
        · exact hpre x hx
      · rintro ⟨pre, post, hl, hpre⟩
        cases pre with
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at hl
          exact absurd (by rw [hl.1]) he
        | cons x pre' =>
          simp only [List.cons_append, List.cons.injEq] at hl
          obtain ⟨rfl, hl⟩ := hl
          exact ⟨pre', post, hl, fun y hy => hpre y (List.mem_cons_of_mem _ hy)⟩

/-- **`basicOk` decides exactly nginx's rule**: accepted iff the header decodes to `(u, p)`, the
user file has an entry `(u, h)` with no earlier entry for `u`, and `p` verifies against `h`. -/
theorem basicOk_iff (users : List (Bytes × Bytes)) (authz : Option Bytes) :
    basicOk users authz = true ↔
      ∃ v u p h pre post, authz = some v ∧ basicCreds v = some (u, p) ∧
        users = pre ++ (u, h) :: post ∧ (∀ e ∈ pre, e.1 ≠ u) ∧ verifyCrypt h p = true := by
  constructor
  · intro hok
    unfold basicOk at hok
    cases authz with
    | none => simp at hok
    | some v =>
      cases hc : basicCreds v with
      | none => simp [hc] at hok
      | some up =>
        obtain ⟨u, p⟩ := up
        simp only [Option.bind_some, hc] at hok
        cases hf : users.find? (·.1 == u) with
        | none => simp [hf] at hok
        | some e =>
          simp only [hf] at hok
          have hu : e.1 = u := by simpa using List.find?_some hf
          obtain ⟨e1, e2⟩ := e
          simp only at hu; subst hu
          obtain ⟨pre, post, hl, hpre⟩ := (find_first_iff users e1 e2).mp hf
          exact ⟨v, e1, p, e2, pre, post, rfl, hc, hl, hpre, hok⟩
  · rintro ⟨v, u, p, h, pre, post, rfl, hc, hl, hpre, hv⟩
    exact basicOk_complete users v u p h hc ((find_first_iff users u h).mpr ⟨pre, post, hl, hpre⟩) hv

end LeanNginx.Proofs
