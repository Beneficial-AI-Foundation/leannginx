import LeanTLS.SHA256

/-!
# SHA-256-crypt (Drepper, "Unix crypt using SHA-256 and SHA-512")

The hashing core of `auth_basic_user_file` (`$5$…` hashes, as made by `openssl passwd -5` and
accepted by glibc's `crypt`). Parsing the stored hash and the access check are in `Auth.lean`.

R16 proves it equal, for every input, to `Drepper.sha256Crypt`, the algorithm written step by
step from Drepper's document (`SRC/LEAN/SPECS/LeanNginx/Vocab/Drepper.lean`). This module imports
nothing from leannginx, on purpose: the separate library `LeanNginxVectors` evaluates SHA-256-crypt
in the kernel (Drepper's `rounds=1000` vector, about a thousand SHA-256 runs, which takes the
kernel tens of CPU-minutes), and it is rebuilt only when this file or LeanTLS changes.
-/

namespace LeanNginx

def sha (b : ByteArray) : ByteArray := LeanTLS.SHA256.hash b

def toBA (b : List UInt8) : ByteArray := ⟨b.toArray⟩

/-- The first `n` bytes of `src` repeated. -/
def cycleTo (src : ByteArray) (n : Nat) : ByteArray :=
  if src.size = 0 then .empty else ⟨((List.range n).map fun i => src.get! (i % src.size)).toArray⟩

/-- `src` repeated `k` times. This simple definition is the specification; compiled code runs
`repeatBFast` instead (`repeatB_eq_fast`). Run as written it would copy the growing result at
every step (`k² · src.size / 2` bytes in all) on a stack `k` frames deep. -/
def repeatB (src : ByteArray) : Nat → ByteArray
  | 0 => .empty
  | k + 1 => src ++ repeatB src k

/-- `acc` followed by `k` copies of `src`. Tail-recursive, and it appends to the one buffer it
owns, so the work is linear in the size of the result. -/
def repeatAcc (src : ByteArray) : Nat → ByteArray → ByteArray
  | 0, acc => acc
  | k + 1, acc => repeatAcc src k (acc ++ src)

def repeatBFast (src : ByteArray) (k : Nat) : ByteArray := repeatAcc src k .empty

theorem repeatB_comm (src : ByteArray) : ∀ k, src ++ repeatB src k = repeatB src k ++ src
  | 0 => by simp [repeatB]
  | k + 1 => by rw [repeatB, ByteArray.append_assoc, ← repeatB_comm src k]

theorem repeatAcc_eq (src : ByteArray) : ∀ k acc, repeatAcc src k acc = acc ++ repeatB src k
  | 0, acc => by simp [repeatAcc, repeatB]
  | k + 1, acc => by rw [repeatAcc, repeatAcc_eq src k, repeatB, ByteArray.append_assoc]

/-- The fast repeat computes the specified one; `@[csimp]` makes compiled code use it. -/
@[csimp] theorem repeatB_eq_fast : @repeatB = @repeatBFast := by
  funext src k; simp [repeatBFast, repeatAcc_eq]

theorem repeatB_size (src : ByteArray) : ∀ k, (repeatB src k).size = k * src.size
  | 0 => by simp [repeatB]
  | k + 1 => by
    simp [repeatB, ByteArray.size_append, repeatB_size src k, Nat.succ_mul, Nat.add_comm]

/-- For each bit of `n`, least significant first: `b` for a one, `pw` for a zero. -/
def bitParts (b pw : ByteArray) : Nat → Nat → ByteArray
  | 0, _ => .empty
  | fuel + 1, n => if n = 0 then .empty else (if n % 2 = 1 then b else pw) ++ bitParts b pw fuel (n / 2)

/-- Round `i` of the main loop: `p` and `s` are the password and salt digests (P and S). -/
def cryptRound (p s : ByteArray) (c : ByteArray) (i : Nat) : ByteArray :=
  sha ((if i % 2 = 1 then p else c) ++ (if i % 3 = 0 then .empty else s) ++
       (if i % 7 = 0 then .empty else p) ++ (if i % 2 = 1 then c else p))

def sha256CryptRaw (pw salt : ByteArray) (rounds : Nat) : ByteArray :=
  let b := sha (pw ++ salt ++ pw)
  let a := sha (pw ++ salt ++ cycleTo b pw.size ++ bitParts b pw 64 pw.size)
  let p := cycleTo (sha (repeatB pw pw.size)) pw.size
  let s := cycleTo (sha (repeatB salt (16 + (a.get! 0).toNat))) salt.size
  (List.range rounds).foldl (cryptRound p s) a

/-- `./0-9A-Za-z`, the crypt base-64 alphabet (`cryptAlphabet_eq` in `Auth.lean` spells it). -/
def cryptAlphabet : List UInt8 :=
  [46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57,
   65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88,
   89, 90,
   97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115,
   116, 117, 118, 119, 120, 121, 122]

def b64From24 (b2 b1 b0 : UInt8) (n : Nat) : List UInt8 :=
  let w := b2.toNat * 65536 + b1.toNat * 256 + b0.toNat
  (List.range n).map fun i => cryptAlphabet.getD (w / 64 ^ i % 64) 0

def cryptEncode256 (c : ByteArray) : List UInt8 :=
  let g (i j k : Nat) := b64From24 (c.get! i) (c.get! j) (c.get! k) 4
  g 0 10 20 ++ g 21 1 11 ++ g 12 22 2 ++ g 3 13 23 ++ g 24 4 14 ++ g 15 25 5 ++ g 6 16 26 ++
  g 27 7 17 ++ g 18 28 8 ++ g 9 19 29 ++ b64From24 0 (c.get! 31) (c.get! 30) 3

theorem b64From24_length (a b c : UInt8) (n : Nat) : (b64From24 a b c n).length = n := by
  simp [b64From24]

theorem cryptEncode256_length (c : ByteArray) : (cryptEncode256 c).length = 43 := by
  simp [cryptEncode256, b64From24_length]

end LeanNginx
