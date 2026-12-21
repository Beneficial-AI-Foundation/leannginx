import LeanNginx.Vocab.Drepper
/-!
# SHA-256-crypt: the implementation is Drepper's algorithm

`sha256CryptRaw` and `cryptEncode256` (`Crypt.lean`, what the server runs) give, for every
password shorter than 2^64 bytes, every salt and every number of rounds, the 43 characters of
`Drepper.sha256Crypt`, the algorithm written step by step from Drepper's document
(`Vocab/Drepper.lean`). The proof unfolds both definitions step by step; nothing is evaluated.
-/

namespace LeanNginx.Proofs
open LeanNginx

theorem crypt_get!_eq_toList (d : ByteArray) (i : Nat) (h : i < d.data.toList.length) :
    d.get! i = d.data.toList[i] := by
  cases d with
  | mk bs =>
    simp only [ByteArray.get!]
    simp at h
    simp [h]

theorem copies_eq_repeatB (x : ByteArray) : ∀ k, Drepper.copies x k = repeatB x k
  | 0 => rfl
  | k + 1 => by
    rw [repeatB, ← copies_eq_repeatB x k]
    rfl

theorem copies_data (x : ByteArray) : ∀ k,
    (Drepper.copies x (k + 1)).data.toList = x.data.toList ++ (Drepper.copies x k).data.toList
  | k => by
    show (x ++ Drepper.copies x k).data.toList = _
    rw [ByteArray.data_append, Array.toList_append]

theorem crypt_size_toList (d : ByteArray) : d.data.toList.length = d.size := by
  cases d; exact Array.length_toList

/-- The digest per block of a string of `n` bytes, written cyclically, as `cycleTo` does. -/
theorem perBlock_list (d : ByteArray) (hd : d.size = 32) (n : Nat) :
    (List.range n).map (fun i => d.get! (i % 32)) = (Drepper.perBlock d n).data.toList := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    by_cases hn : n < 32
    · have h1 : n / 32 = 0 := Nat.div_eq_of_lt hn
      have h2 : n % 32 = n := Nat.mod_eq_of_lt hn
      simp only [Drepper.perBlock, h1, h2]
      have he : Drepper.copies d 0 = .empty := rfl
      rw [he, ByteArray.empty_append, ByteArray.data_extract, Array.toList_extract]
      apply List.ext_getElem
      · simp [hd]; omega
      · intro i h1 h2
        simp only [List.getElem_map, List.getElem_range, List.extract_eq_take_drop, List.drop_zero, Nat.sub_zero,
          List.getElem_take]
        rw [Nat.mod_eq_of_lt (by simp at h1; omega)]
        apply crypt_get!_eq_toList
    · obtain ⟨m, rfl⟩ : ∃ m, n = 32 + m := ⟨n - 32, by omega⟩
      rw [List.range_add, List.map_append, List.map_map]
      have hq : (32 + m) / 32 = m / 32 + 1 := by omega
      have hr : (32 + m) % 32 = m % 32 := by omega
      have hfun : ((fun i => d.get! (i % 32)) ∘ (32 + ·)) = fun i => d.get! (i % 32) := by
        funext i; simp only [Function.comp]; congr 1; omega
      rw [hfun, ih m (by omega)]
      simp only [Drepper.perBlock, hq, hr, ByteArray.data_append, Array.toList_append,
        copies_data, List.append_assoc]
      congr 1
      apply List.ext_getElem
      · simp [hd]
      · intro i h1 h2
        simp only [List.getElem_map, List.getElem_range]
        simp at h1
        rw [Nat.mod_eq_of_lt h1]
        exact crypt_get!_eq_toList d i h2

theorem cycleTo_eq_perBlock (d : ByteArray) (hd : d.size = 32) (n : Nat) :
    cycleTo d n = Drepper.perBlock d n := by
  unfold cycleTo
  split
  · omega
  apply ByteArray.ext
  apply Array.ext'
  simp only [hd]
  exact perBlock_list d hd n

theorem cycleTo_hash (m : ByteArray) (n : Nat) :
    cycleTo (LeanTLS.SHA256.hash m) n = Drepper.perBlock (LeanTLS.SHA256.hash m) n :=
  cycleTo_eq_perBlock _ (LeanTLS.SHA256.hash_size m) n

theorem bitParts_eq_perBit (b pw : ByteArray) :
    ∀ fuel n, n < 2 ^ fuel → bitParts b pw fuel n = Drepper.perBit b pw n
  | 0, n, h => by
    have : n = 0 := by simp at h; omega
    subst this; rw [Drepper.perBit]; rfl
  | fuel + 1, n, h => by
    rw [bitParts, Drepper.perBit]
    by_cases hn : n = 0
    · simp [hn]
    · simp only [hn, ite_false]
      rw [bitParts_eq_perBit b pw fuel (n / 2) (by rw [Nat.pow_succ] at h; omega)]

theorem foldl_cryptRound (p s a : ByteArray) : ∀ r,
    (List.range r).foldl (cryptRound p s) a = Drepper.C a p s r
  | 0 => rfl
  | r + 1 => by
    rw [List.range_succ, List.foldl_append, foldl_cryptRound p s a r]
    simp only [List.foldl_cons, List.foldl_nil, Drepper.C, Drepper.round, cryptRound, sha,
      Drepper.H, ne_eq, ite_not]

theorem drepper_alphabet_eq : Drepper.alphabet = cryptAlphabet := by
  rw [cryptAlphabet_eq]; rfl

theorem drepper_encode_eq (c : ByteArray) : cryptEncode256 c = Drepper.encode c := by
  simp only [cryptEncode256, Drepper.encode, Drepper.b64, b64From24, drepper_alphabet_eq,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]

theorem crypt_toBA_size (b : Bytes) : (toBA b).size = b.length := by
  simp [toBA, ByteArray.size]

/-- **The server's SHA-256-crypt is Drepper's**, for every password (shorter than 2^64 bytes),
salt and number of rounds. -/
theorem sha256Crypt_eq_drepper (pw salt : Bytes) (rounds : Nat) (hl : pw.length < 2 ^ 64) :
    cryptEncode256 (sha256CryptRaw (toBA pw) (toBA salt) rounds) =
      Drepper.sha256Crypt pw salt rounds := by
  simp only [sha256CryptRaw, Drepper.sha256Crypt, crypt_toBA_size, drepper_encode_eq,
    foldl_cryptRound, ← copies_eq_repeatB]
  simp only [sha, Drepper.H, cycleTo_hash, bitParts_eq_perBit _ _ 64 _ hl]

end LeanNginx.Proofs
