import LeanNginx.Auth
/-!
# SHA-256-crypt as Drepper describes it

The reference that `verifyCrypt` is proved equal to (R16): U. Drepper, "Unix crypt using SHA-256
and SHA-512" (2008, the specification glibc and libxcrypt implement), the algorithm for SHA-256,
written step by step. The comments give the numbers of the steps in that document. It is written
to be read next to the document, not to be run: `C` below recomputes nothing cleverly, and the
compiled server runs `sha256CryptRaw` (`Crypt.lean`) instead, which R16 proves gives the same
43 characters for every password of at most 511 bytes, every salt and every number of rounds.

`H` is SHA-256 (FIPS 180-4) as LeanTLS implements it; R16 also checks it, in the kernel, on the
FIPS 180-4 example messages.
-/

namespace LeanNginx.Drepper

/-- SHA-256 of a byte string (LeanTLS's `SHA256.hash`). -/
def H (m : ByteArray) : ByteArray := LeanTLS.SHA256.hash m

/-- `k` copies of `x`, one after the other. -/
def copies (x : ByteArray) (k : Nat) : ByteArray := (List.replicate k x).foldr (· ++ ·) .empty

/-- Steps 9–10 (and 16, 20): for each whole block of 32 bytes in a string of `n` bytes, the
32-byte digest `d`; then, for the remaining `n mod 32` bytes, the first `n mod 32` bytes of `d`. -/
def perBlock (d : ByteArray) (n : Nat) : ByteArray := copies d (n / 32) ++ d.extract 0 (n % 32)

/-- Step 11: for every bit of the number `n`, lowest bit first, up to and including the highest
bit that is 1: the digest `b` for a 1, the password `pw` for a 0. -/
def perBit (b pw : ByteArray) (n : Nat) : ByteArray :=
  if n = 0 then .empty else (if n % 2 = 1 then b else pw) ++ perBit b pw (n / 2)
termination_by n
decreasing_by omega

/-- Step 21, round `i` (counted from 0) of the main loop, from the previous result `c`: the
digest of the password sequence P if `i` is odd, else `c`; then the salt sequence S if `i` is not
divisible by 3; then P if `i` is not divisible by 7; then `c` if `i` is odd, else P. -/
def round (p s c : ByteArray) (i : Nat) : ByteArray :=
  H ((if i % 2 = 1 then p else c) ++
     (if i % 3 ≠ 0 then s else .empty) ++
     (if i % 7 ≠ 0 then p else .empty) ++
     (if i % 2 = 1 then c else p))

/-- Step 21: the result after `i` rounds. Before the first round it is digest A (step 12). -/
def C (a p s : ByteArray) : Nat → ByteArray
  | 0 => a
  | i + 1 => round p s (C a p s i) i

/-- Step 22: the base-64 alphabet of crypt, `./0-9A-Za-z`. -/
def alphabet : List UInt8 := b!"./0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz"

/-- Step 22: `n` characters for the 24-bit number with bytes `b2 b1 b0` (most significant
first), six bits per character, lowest six bits first. -/
def b64 (b2 b1 b0 : UInt8) (n : Nat) : List UInt8 :=
  (List.range n).map fun i =>
    alphabet.getD ((b2.toNat * 65536 + b1.toNat * 256 + b0.toNat) / 64 ^ i % 64) 0

/-- Step 22: the final 32-byte digest as 43 characters: the bytes three at a time in the order of
Drepper's table (four characters each), then bytes 31 and 30 (three characters). -/
def encode (c : ByteArray) : List UInt8 :=
  ([(0, 10, 20), (21, 1, 11), (12, 22, 2), (3, 13, 23), (24, 4, 14),
    (15, 25, 5), (6, 16, 26), (27, 7, 17), (18, 28, 8), (9, 19, 29)].flatMap
      fun (i, j, k) => b64 (c.get! i) (c.get! j) (c.get! k) 4) ++
  b64 0 (c.get! 31) (c.get! 30) 3

/-- SHA-256-crypt of the password `pw` with the salt `salt` and `rounds` rounds: the 43
characters that follow the last `$` of the stored hash. -/
def sha256Crypt (pw salt : Bytes) (rounds : Nat) : Bytes :=
  let pw' := toBA pw
  let salt' := toBA salt
  -- Steps 4–8: digest B of password, salt, password.
  let B := H (pw' ++ salt' ++ pw')
  -- Steps 1–3 and 9–12: digest A of password, salt, B per block of the password, and B or the
  -- password per bit of the password's length.
  let A := H (pw' ++ salt' ++ perBlock B pw.length ++ perBit B pw' pw.length)
  -- Steps 13–15: digest DP of the password repeated once for every byte of the password.
  let DP := H (copies pw' pw.length)
  -- Step 16: the sequence P, DP per block of the password.
  let P := perBlock DP pw.length
  -- Steps 17–19: digest DS of the salt repeated 16 + (first byte of A) times.
  let DS := H (copies salt' (16 + (A.get! 0).toNat))
  -- Step 20: the sequence S, DS per block of the salt.
  let S := perBlock DS salt.length
  -- Steps 21–22: the rounds, then the encoding.
  encode (C A P S rounds)

end LeanNginx.Drepper
