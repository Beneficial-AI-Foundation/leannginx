import LeanNginx.SpecAuthRegex
/-! Lemmas for the fixed work of an `auth_basic` check (`checkRun`, R60): the SHA-256 compression
count of one SHA-256-crypt run is bounded by `workBound`, so the padding brings every check to the
same count. -/

namespace LeanNginx.Proofs
open LeanNginx

/-- The cost model counts what `LeanTLS.SHA256.hash` runs: it compresses `(pad m).size / 64`
blocks, which is `shaBlocks m.size`. -/
theorem shaBlocks_pad (m : ByteArray) : (LeanTLS.SHA256.pad m).size / 64 = shaBlocks m.size := by
  rw [LeanTLS.SHA256.pad_size]; unfold LeanTLS.SHA256.padZeros shaBlocks; omega

theorem shaBlocks_mono {a b : Nat} (h : a ≤ b) : shaBlocks a ≤ shaBlocks b :=
  Nat.div_le_div_right (by omega)

theorem toBA_size (b : Bytes) : (toBA b).size = b.length := by
  show b.toArray.size = b.length; simp

theorem cycleTo_size (src : ByteArray) (n : Nat) (h : src.size ≠ 0) : (cycleTo src n).size = n := by
  unfold cycleTo; rw [if_neg h]; show (List.toArray _).size = n; simp

theorem bitParts_size_le (b pw : ByteArray) : ∀ (fuel n k : Nat), n < 2 ^ k →
    (bitParts b pw fuel n).size ≤ k * (b.size + pw.size)
  | 0, _, _, _ => by simp [bitParts]
  | fuel + 1, n, k, h => by
    unfold bitParts
    split
    · simp
    · rename_i hn
      cases k with
      | zero => simp at h; omega
      | succ k =>
        have ih := bitParts_size_le b pw fuel (n / 2) k (by rw [Nat.pow_succ] at h; omega)
        rw [ByteArray.size_append]
        have : (if n % 2 = 1 then b else pw).size ≤ b.size + pw.size := by split <;> omega
        rw [Nat.succ_mul]; omega

/-- Every main-loop round hashes at most `2P + 48` bytes. -/
theorem roundsW_le (p s : ByteArray) (P : Nat) (hp : p.size ≤ P) (hs : s.size ≤ 16) :
    ∀ (l : List Nat) (c : ByteArray) (w : Nat), c.size = 32 →
      (l.foldl (cryptRoundW p s) (c, w)).2 ≤ w + l.length * shaBlocks (2 * P + 48)
  | [], _, w, _ => by simp
  | i :: l, c, w, hc => by
    simp only [List.foldl_cons]
    have hstep : (cryptRoundW p s (c, w) i).2 ≤ w + shaBlocks (2 * P + 48) := by
      have hm : shaBlocks ((if i % 2 = 1 then p else c) ++ (if i % 3 = 0 then ByteArray.empty else s) ++
          (if i % 7 = 0 then ByteArray.empty else p) ++ (if i % 2 = 1 then c else p)).size ≤
          shaBlocks (2 * P + 48) := by
        apply shaBlocks_mono
        simp only [ByteArray.size_append]
        split <;> split <;> split
        all_goals (try simp only [ByteArray.size_empty])
        all_goals omega
      unfold cryptRoundW
      dsimp only
      omega
    have hsz : (cryptRoundW p s (c, w) i).1.size = 32 := by unfold cryptRoundW; exact sha_size _
    generalize cryptRoundW p s (c, w) i = q at hstep hsz ⊢
    obtain ⟨c', w'⟩ := q
    have ih := roundsW_le p s P hp hs l c' w' hsz
    have hm : (l.length + 1) * shaBlocks (2 * P + 48) =
        l.length * shaBlocks (2 * P + 48) + shaBlocks (2 * P + 48) := Nat.succ_mul _ _
    simp only [List.length_cons]
    dsimp only at hstep
    omega

/-- **One SHA-256-crypt run compresses at most `workBound P R` blocks** for a password of at most
`P` bytes (and under 1024), a salt of at most 16 bytes and at most `R` rounds. -/
theorem sha256CryptW_le (pw salt : ByteArray) (n P R : Nat) (hp : pw.size ≤ P)
    (hP : pw.size < 1024) (hs : salt.size ≤ 16) (hn : n ≤ R) :
    (sha256CryptW pw salt n).2 ≤ workBound P R := by
  unfold sha256CryptW
  dsimp only
  generalize hB : sha (pw ++ salt ++ pw) = B
  have hBs : B.size = 32 := hB ▸ sha_size _
  generalize hA : sha (pw ++ salt ++ cycleTo B pw.size ++ bitParts B pw 64 pw.size) = A
  have hAs : A.size = 32 := hA ▸ sha_size _
  refine Nat.le_trans (roundsW_le _ _ P ?_ ?_ _ A _ hAs) ?_
  · rw [cycleTo_size _ _ (by rw [sha_size]; decide)]; exact hp
  · rw [cycleTo_size _ _ (by rw [sha_size]; decide)]; exact hs
  rw [List.length_range]
  unfold workBound
  have h1 : shaBlocks (pw ++ salt ++ pw).size ≤ shaBlocks (2 * P + 16) :=
    shaBlocks_mono (by simp only [ByteArray.size_append]; omega)
  have hb := bitParts_size_le B pw 64 pw.size 10 (by omega)
  have h2 : shaBlocks (pw ++ salt ++ cycleTo B pw.size ++ bitParts B pw 64 pw.size).size ≤
      shaBlocks (2 * P + 16 + 10 * (P + 32)) := by
    apply shaBlocks_mono
    simp only [ByteArray.size_append]
    rw [cycleTo_size _ _ (by rw [hBs]; decide)]
    rw [hBs] at hb
    omega
  have h3 : shaBlocks (repeatB pw pw.size).size ≤ shaBlocks (P * P) := by
    rw [repeatB_size]; exact shaBlocks_mono (Nat.mul_le_mul hp hp)
  have h4 : shaBlocks (repeatB salt (16 + (A.get! 0).toNat)).size ≤ shaBlocks (16 * 271) := by
    rw [repeatB_size]
    apply shaBlocks_mono
    have : (A.get! 0).toNat < 256 := (A.get! 0).toNat_lt
    have h' : 16 + (A.get! 0).toNat ≤ 271 := by omega
    calc (16 + (A.get! 0).toNat) * salt.size ≤ 271 * 16 := Nat.mul_le_mul h' hs
      _ = 16 * 271 := by decide
  have h5 : n * shaBlocks (2 * P + 48) ≤ R * shaBlocks (2 * P + 48) := Nat.mul_le_mul_right _ hn
  omega

/-- **The cost of a check.** For a password within `maxPasswordLen`, the check compresses exactly
`workBound (capLen pw.length) (fileRounds users) + 1` blocks, visits every entry of the file once
and compares 43 encoding bytes, whatever the user name, the stored hash and the password's
bytes are. -/
theorem checkRun_cost (users : List (Bytes × Bytes)) (u pw : Bytes) (hl : pw.length ≤ maxPasswordLen) :
    (checkRun users u pw).2 = ⟨workBound (capLen pw.length) (fileRounds users) + 1, users.length, 43⟩ := by
  have hb : (sha256CryptW (toBA pw) (toBA (authRun users u).1) (authRun users u).2.1).2 ≤
      workBound (capLen pw.length) (fileRounds users) := by
    have hr := Spec.authRun_bounds users u
    apply sha256CryptW_le
    · rw [toBA_size]; unfold capLen; omega
    · rw [toBA_size]; unfold maxPasswordLen at hl; omega
    · rw [toBA_size]; exact hr.1
    · exact hr.2
  unfold checkRun
  simp only [AuthCost.mk.injEq, and_true]
  omega

end LeanNginx.Proofs
