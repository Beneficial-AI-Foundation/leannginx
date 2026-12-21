import LeanNginx.Route
import LeanNginx.Crypt

/-!
# HTTP Basic authentication (`auth_basic`, `auth_basic_user_file`)

Credentials come from the `Authorization: Basic …` header (RFC 7617). The user file uses nginx's
htpasswd format, `user:hash` per line; hashes are SHA-256-crypt (`$5$…`, as made by
`openssl passwd -5`), the scheme glibc's `crypt` — and so nginx on Linux — accepts. The hashing
is in `Crypt.lean`; the kernel checks it on Drepper's `rounds=1000` vector
(`Spec.verifyCrypt_drepper_rounds1000`). As in nginx, only the first line for a user name counts.
Other hash formats (`{SHA}`, `$apr1$`, `$1$`, `$6$`, plain text) are never accepted
(`unusableUsers` lists such users).

`routeAuth` puts the check in front of `route`, after the `allow`/`deny` check (403,
`accessDenied`). Like nginx, a `return` in the server or the selected location answers before
access checks run.
-/

namespace LeanNginx

/-! ## Base64 (RFC 4648) -/

def b64Val (c : UInt8) : Option Nat :=
  if isUpper c then some (c.toNat - 65)
  else if isLowerA c then some (c.toNat - 71)
  else if isDigit c then some (c.toNat + 4)
  else if c == 43 then some 62
  else if c == 47 then some 63
  else none

def b64Groups : List Nat → Option Bytes
  | a :: b :: c :: d :: r =>
    let n := a * 262144 + b * 4096 + c * 64 + d
    (b64Groups r).map fun rest => (n / 65536).toUInt8 :: (n / 256 % 256).toUInt8 :: (n % 256).toUInt8 :: rest
  | [a, b, c] => let n := a * 262144 + b * 4096 + c * 64; some [(n / 65536).toUInt8, (n / 256 % 256).toUInt8]
  | [a, b] => some [((a * 262144 + b * 4096) / 65536).toUInt8]
  | [] => some []
  | [_] => none

/-- Base64 decoding, as lenient as nginx's `ngx_decode_base64` (which `auth_basic` uses) and
no more: trailing `=` are dropped whatever their number, padding may be missing, and the unused
low bits of the last character are ignored. Like nginx, a length of 1 mod 4 (after the padding)
is refused (`b64Decode_len_mod4`) and so is any byte outside the alphabet. Stricter than nginx:
nginx stops at the first `=` and ignores what follows it; here an `=` before other characters is
refused. Decoding inverts `b64Encode` (`b64Decode_encode`). -/
def b64Decode (s : Bytes) : Option Bytes :=
  (((s.reverse.dropWhile (· == 61)).reverse).mapM b64Val).bind b64Groups

/-- The base-64 alphabet: `A-Z a-z 0-9 + /` (RFC 4648 §4). -/
def b64Alphabet : Bytes := b!"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/"

def b64Char (k : Nat) : UInt8 := b64Alphabet.getD k 61

/-- Base64 encoding with `=` padding (RFC 4648 §4): what a client sends in `Authorization`. -/
def b64Encode : Bytes → Bytes
  | x :: y :: z :: r =>
    let n := x.toNat * 65536 + y.toNat * 256 + z.toNat
    [b64Char (n / 262144), b64Char (n / 4096 % 64), b64Char (n / 64 % 64), b64Char (n % 64)] ++
      b64Encode r
  | [x, y] =>
    let n := x.toNat * 65536 + y.toNat * 256
    [b64Char (n / 262144), b64Char (n / 4096 % 64), b64Char (n / 64 % 64), 61]
  | [x] =>
    let n := x.toNat * 65536
    [b64Char (n / 262144), b64Char (n / 4096 % 64), 61, 61]
  | [] => []

/-! ## Credentials -/

/-- `Basic <base64(user:password)>` → `(user, password)`; the scheme name is case-insensitive. -/
def basicCreds (v : Bytes) : Option (Bytes × Bytes) :=
  match splitFirst 32 (trimWS v) with
  | (scheme, some rest) =>
    if lowerB scheme == b!"basic" then
      match (b64Decode (trimWS rest)).map (splitFirst 58) with
      | some (u, some p) => some (u, p)
      | _ => none
    else none
  | _ => none

/-- htpasswd lines `user:hash[:comment]`; blank lines and `#` comments are skipped. As in nginx
(`ngx_http_auth_basic_handler`), the hash ends at the first `:` or CR. A line whose user name
contains a CR is dropped (no client could send it and match). So no user name or hash contains
`:`, LF or CR (`parseUsers_clean`). -/
def parseUsers (f : Bytes) : List (Bytes × Bytes) :=
  (splitOnByte 10 f).filterMap fun l =>
    let l := trimWS (stripCR l)
    if l.isEmpty || l.head? == some 35 then none
    else match splitFirst 58 l with
      | (u, some rest) =>
        if u.contains 13 then none else some (u, (splitFirst 58 rest).1.takeWhile (· != 13))
      | _ => none

/-! ## SHA-256-crypt (Drepper, "Unix crypt using SHA-256 and SHA-512")

The hashing itself is in `Crypt.lean`. -/

theorem cryptAlphabet_eq :
    cryptAlphabet = b!"./0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz" := by
  decide +kernel

/-- `$5$[rounds=N$]salt$hash` → `(rounds, salt, hash)`.

Fail-closed, like nginx: nginx compares the stored string with the whole of glibc's
`crypt(password, stored)`, and glibc writes the rounds it used (clamped to 1000‥999999999, in
plain decimal) and the salt it used (at most 16 bytes) into that output. A stored hash with
rounds outside that range or not in canonical decimal (`rounds=10`, `rounds=01000`), or with a
salt longer than 16 bytes, therefore never matches in nginx, and it is refused here as well
(`parseCrypt5_bounds`) instead of being clamped or cut. -/
def parseCrypt5 (h : Bytes) : Option (Nat × Bytes × Bytes) :=
  match splitOnByte 36 h with
  | [[], [53], r, salt, enc] =>
    if isPrefixB b!"rounds=" r && salt.length ≤ 16 then
      match parseNat? (r.drop 7) with
      | some n =>
        if 1000 ≤ n && n ≤ 999999999 && decDigits n == r.drop 7 then some (n, salt, enc) else none
      | none => none
    else none
  | [[], [53], salt, enc] => if salt.length ≤ 16 then some (5000, salt, enc) else none
  | _ => none

/-- The longest password that is hashed, in bytes. 511 is what libxcrypt accepts (the `crypt`
behind nginx on current Linux systems: `CRYPT_MAX_PASSPHRASE_SIZE` is 512 with the terminator),
so no password that works with nginx there is refused here. SHA-256-crypt hashes the password
repeated `pw.size` times, and then `2 · pw.size` bytes or more in each of its rounds; the
password comes straight from a request header, so without a limit a single request could ask
for minutes of hashing. With it, the largest buffer built is under 256 KiB
(`cryptWork_bounded` in `Spec.lean`). -/
def maxPasswordLen : Nat := 511

/-- Does `pw` match the stored SHA-256-crypt hash `h`? Any other hash format never matches, and
neither does a password longer than `maxPasswordLen`: that one is refused before anything is
hashed. -/
def verifyCrypt (h pw : Bytes) : Bool :=
  if maxPasswordLen < pw.length then false
  else match parseCrypt5 h with
    | some (rounds, salt, enc) => cryptEncode256 (sha256CryptRaw (toBA pw) (toBA salt) rounds) == enc
    | none => false

-- Vectors from `openssl passwd -5`, evaluated at build time by the compiled code (R16 proves
-- `verifyCrypt` equal to Drepper's algorithm for every input; the kernel checks Drepper's
-- `rounds=1000` vector in the separate library `LeanNginxVectors`, `lake build LeanNginxVectors`):
-- short password, 16-byte salt, password longer than one digest, wrong password.
#guard verifyCrypt b!"$5$saltstring$5B8vYYiY.CVt1RlTTf8KbXBH3hsxY/GNooZaBBGWEc5" b!"Hello world!"
#guard verifyCrypt b!"$5$saltstringsaltst$a5C8Ofk71MUIoKve2QuP9FMl.dwNgseF5tR1LGAL7iB" b!"Hello world!"
#guard verifyCrypt b!"$5$abc$qW8rTLSXKNArKNacA48LAFAdZNWfi84zou2Lg9tY4j3"
  b!"a much longer password that is more than thirty-two bytes long!!"
#guard !verifyCrypt b!"$5$saltstring$5B8vYYiY.CVt1RlTTf8KbXBH3hsxY/GNooZaBBGWEc5" b!"Hello world"
-- The longest password accepted, 511 times `a` (hash from glibc/libxcrypt `crypt`), and one byte more.
#guard verifyCrypt b!"$5$rounds=1000$abc$Ds.3pDoIC42Vj2zijQnxXjRMQBosgjgz4XxSxuL0yJ8" (List.replicate 511 97)
#guard !verifyCrypt b!"$5$rounds=1000$abc$Ds.3pDoIC42Vj2zijQnxXjRMQBosgjgz4XxSxuL0yJ8" (List.replicate 512 97)
-- Drepper's vectors with rounds=10 (stored as glibc writes them, `rounds=1000`) and rounds=5000.
#guard verifyCrypt b!"$5$rounds=1000$roundstoolow$yfvwcWrQ8l/K0DAWyuPMDNHpIVlTQebY9l/gL972bIC"
  b!"the minimum number is still observed"
#guard verifyCrypt b!"$5$rounds=5000$toolongsaltstrin$Un/5jzAHMgOGZ5.mWJpuVolil07guHPvOW8mGRcvxa5"
  b!"This is just a test"

/-! ## The access check -/

/-- Valid credentials in the `Authorization` header: like nginx, the password is checked against
the hash on the *first* line of the user file with the name sent; later lines with the same name
are never consulted. -/
def basicOk (users : List (Bytes × Bytes)) (authz : Option Bytes) : Bool :=
  match authz.bind basicCreds with
  | some (u, p) =>
    match users.find? (·.1 == u) with
    | some e => verifyCrypt e.2 p
    | none => false
  | none => false

/-- `verifyCrypt` refuses every password for a stored hash it cannot parse. -/
theorem verifyCrypt_unparsed (h pw : Bytes) (hp : parseCrypt5 h = none) : verifyCrypt h pw = false := by
  unfold verifyCrypt; split
  · rfl
  · rw [hp]

/-- The largest `rounds` of the user file's SHA-256-crypt hashes, and at least 1000 (the smallest
`parseCrypt5` accepts). Every check against this file costs what this many rounds cost at the
caps (`authCost_uniform`). -/
def fileRounds (users : List (Bytes × Bytes)) : Nat :=
  (users.filterMap fun e => (parseCrypt5 e.2).map (·.1)).foldl max 1000

/-! ## The check as it runs: a fixed amount of work

The cost model is an operation count, kept by the code that runs: the number of SHA-256
compressions (64-byte blocks, `shaBlocks`: what `LeanTLS.SHA256.hash` runs, `shaBlocks_pad`),
the number of user-file entries visited, and the number of encoding bytes compared. The check
visits every entry of the file (`findUserAll`), hashes the password once with the entry's salt and
rounds (or a 16-byte padding salt and the file's largest rounds when there is no usable entry),
adds padding compressions up to a bound that depends only on the file's largest rounds and the
password-length cap (`workBound`), and compares the 43-byte encodings in 43 steps without an
early exit (`ctEq`). Wall-clock time is not modelled: the count is of SHA-256 blocks, entries and
compared bytes; the time a compression or a comparison step takes is the hardware's and the Lean
runtime's (trusted). -/

/-- SHA-256 compressions for a message of `n` bytes (FIPS 180-4 §5.1.1: the message, the `1` bit,
zero padding and the 64-bit length fill whole 64-byte blocks). -/
def shaBlocks (n : Nat) : Nat := (n + 72) / 64

/-- Passwords up to this length cost the same as a password of exactly this length: the work of
a check is padded to `workBound uniformPasswordLen (fileRounds users)`. A longer password (up to
`maxPasswordLen`) costs what its own length costs, a value that depends only on that length, which
the client chose. -/
def uniformPasswordLen : Nat := 64

/-- The length the work of a check is padded to: the cap, or the password's own length above it. -/
def capLen (n : Nat) : Nat := max n uniformPasswordLen

/-- `sha` with its cost: the digest and the compressions it ran. -/
def shaW (b : ByteArray) : ByteArray × Nat := (sha b, shaBlocks b.size)

/-- Round `i` of the main loop (`cryptRound`) with the compressions counted so far. -/
def cryptRoundW (p s : ByteArray) (cw : ByteArray × Nat) (i : Nat) : ByteArray × Nat :=
  let m := (if i % 2 = 1 then p else cw.1) ++ (if i % 3 = 0 then .empty else s) ++
           (if i % 7 = 0 then .empty else p) ++ (if i % 2 = 1 then cw.1 else p)
  (sha m, cw.2 + shaBlocks m.size)

/-- SHA-256-crypt (`sha256CryptRaw`, `sha256CryptW_fst`) with the number of SHA-256 compressions
it runs. -/
def sha256CryptW (pw salt : ByteArray) (rounds : Nat) : ByteArray × Nat :=
  let m1 := pw ++ salt ++ pw
  let b := sha m1
  let m2 := pw ++ salt ++ cycleTo b pw.size ++ bitParts b pw 64 pw.size
  let a := sha m2
  let m3 := repeatB pw pw.size
  let p := cycleTo (sha m3) pw.size
  let m4 := repeatB salt (16 + (a.get! 0).toNat)
  let s := cycleTo (sha m4) salt.size
  (List.range rounds).foldl (cryptRoundW p s)
    (a, shaBlocks m1.size + shaBlocks m2.size + shaBlocks m3.size + shaBlocks m4.size)

/-- An upper bound of the compressions of one SHA-256-crypt run with a password of at most `P`
bytes (`P < 1024`), a salt of at most 16 bytes and at most `R` rounds (`sha256CryptW_le`): the
setup's four hashes and `R` rounds of at most `2P + 48` bytes each. -/
def workBound (P R : Nat) : Nat :=
  shaBlocks (2 * P + 16) + shaBlocks (2 * P + 16 + 10 * (P + 32)) + shaBlocks (P * P) +
    shaBlocks (16 * 271) + R * shaBlocks (2 * P + 48)

/-- `k` chained SHA-256 runs over a 32-byte digest, one compression each: the padding work. -/
def padChain (seed : ByteArray) : Nat → ByteArray
  | 0 => seed
  | k + 1 => padChain (sha seed) k

/-- The first entry of the file for user `u`, found by visiting every entry (no early exit: the
number of entries visited is the file's length whatever `u` is). Equal to `users.find?`
(`findUserAll_eq`). -/
def findUserAll (users : List (Bytes × Bytes)) (u : Bytes) : Option (Bytes × Bytes) :=
  users.foldl (fun acc e => match acc with
    | some _ => acc
    | none => if e.1 == u then some e else none) none

/-- The salt, rounds and expected encoding of the check for user name `u`: the first entry's, when
it has a usable hash; otherwise the padding salt, the file's largest rounds and no expected
encoding (such a check never matches). -/
def dummySalt : Bytes := b!"lnginx.dummysalt"

def authRun (users : List (Bytes × Bytes)) (u : Bytes) : Bytes × Nat × Option Bytes :=
  match findUserAll users u with
  | some e =>
    match parseCrypt5 e.2 with
    | some (n, salt, enc) => (salt, n, some enc)
    | none => (dummySalt, fileRounds users, none)
  | none => (dummySalt, fileRounds users, none)

/-- The XOR-OR of the first 43 bytes of `a` and `b` (missing bytes read as 0), in 43 steps. -/
def ctDiff (a b : List UInt8) : Nat :=
  (List.range 43).foldl (fun acc i => acc ||| ((a.getD i 0).toNat ^^^ (b.getD i 0).toNat)) 0

/-- Comparison of two hash encodings in a fixed 43 steps (no early exit at the first difference):
equal exactly when `a = b`, for an `a` of 43 bytes (`ctEq_iff`). -/
def ctEq (a b : List UInt8) : Bool := (ctDiff a b == 0) && (a.length == 43) && (b.length == 43)

/-- One check of password `pw` for user name `u`, with its cost (`AuthCost`): the run of
`authRun`, padded with `padChain` to `workBound (capLen pw.length) (fileRounds users) + 1`
compressions, then the fixed-step comparison. The padding is computed first and its result is part
of the answer (`padDone`, always true), so it is never skipped. -/
structure AuthCost where
  /-- SHA-256 compressions. -/
  blocks : Nat
  /-- User-file entries visited. -/
  entries : Nat
  /-- Encoding bytes compared. -/
  compared : Nat
  deriving Repr, DecidableEq

def checkRun (users : List (Bytes × Bytes)) (u pw : Bytes) : Bool × AuthCost :=
  let r := authRun users u
  let hw := sha256CryptW (toBA pw) (toBA r.1) r.2.1
  let target := workBound (capLen pw.length) (fileRounds users) + 1
  let pad := target - hw.2
  let padDone := (padChain hw.1 pad).size == 32
  let enc := cryptEncode256 hw.1
  let ok := match r.2.2 with
    | some e => ctEq enc e
    | none => ctEq enc enc && false
  (padDone && ok, ⟨hw.2 + pad, users.length, 43⟩)

/-- `basicOk` as it runs: a password longer than `maxPasswordLen` is refused before any hashing
(its length is the client's own); otherwise `checkRun` decides. Equal to `basicOk`
(`basicOk_eq_timed`, `@[csimp]`). -/
def basicOkTimed (users : List (Bytes × Bytes)) (authz : Option Bytes) : Bool :=
  match authz.bind basicCreds with
  | some (u, p) =>
    if maxPasswordLen < p.length then false
    else (checkRun users u p).1
  | none => false

/-- The cost of the check of `authz` (zero when it carries no Basic credentials or the password is
over `maxPasswordLen`). -/
def basicOkCost (users : List (Bytes × Bytes)) (authz : Option Bytes) : AuthCost :=
  match authz.bind basicCreds with
  | some (u, p) =>
    if maxPasswordLen < p.length then ⟨0, 0, 0⟩
    else (checkRun users u p).2
  | none => ⟨0, 0, 0⟩

theorem cryptEncode256_isEmpty (c : ByteArray) : (cryptEncode256 c).isEmpty = false := by
  cases h : cryptEncode256 c with
  | nil => have := cryptEncode256_length c; rw [h] at this; cases this
  | cons _ _ => rfl

theorem sha_size (b : ByteArray) : (sha b).size = 32 := LeanTLS.SHA256.hash_size b

theorem padChain_size (seed : ByteArray) (h : seed.size = 32) : ∀ k, (padChain seed k).size = 32
  | 0 => by simpa [padChain] using h
  | k + 1 => by simp only [padChain]; exact padChain_size (sha seed) (sha_size seed) k

theorem cryptRoundW_fold_fst (p s : ByteArray) : ∀ (l : List Nat) (c : ByteArray) (w : Nat),
    (l.foldl (cryptRoundW p s) (c, w)).1 = l.foldl (cryptRound p s) c
  | [], _, _ => rfl
  | i :: l, c, w => by
    simp only [List.foldl_cons]
    exact cryptRoundW_fold_fst p s l _ _

/-- The counted run computes SHA-256-crypt. -/
theorem sha256CryptW_fst (pw salt : ByteArray) (rounds : Nat) :
    (sha256CryptW pw salt rounds).1 = sha256CryptRaw pw salt rounds := by
  unfold sha256CryptW sha256CryptRaw
  exact cryptRoundW_fold_fst _ _ _ _ _

theorem findUserAll_go (u : Bytes) : ∀ (users : List (Bytes × Bytes)) (acc : Option (Bytes × Bytes)),
    users.foldl (fun acc e => match acc with
      | some _ => acc
      | none => if e.1 == u then some e else none) acc = (acc <|> users.find? (·.1 == u))
  | [], acc => by cases acc <;> rfl
  | e :: es, acc => by
    simp only [List.foldl_cons, List.find?_cons]
    cases acc with
    | some x => rw [findUserAll_go u es (some x)]; (try rfl)
    | none =>
      by_cases he : (e.1 == u) = true
      · simp only [he, ↓reduceIte]; rw [findUserAll_go u es (some e)]; (try rfl)
      · simp only [he, Bool.false_eq_true, ↓reduceIte]; rw [findUserAll_go u es none]; (try rfl)

/-- Visiting every entry finds the first entry for the user, as `find?` does. -/
theorem findUserAll_eq (users : List (Bytes × Bytes)) (u : Bytes) :
    findUserAll users u = users.find? (·.1 == u) := by
  unfold findUserAll; rw [findUserAll_go]; rfl

theorem nat_xor_eq_zero (a b : Nat) : a ^^^ b = 0 ↔ a = b := by
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    have := congrArg (Nat.testBit · i) h
    simp only [Nat.testBit_xor, Nat.zero_testBit] at this
    cases ha : a.testBit i <;> cases hb : b.testBit i <;> simp_all
  · rintro rfl; exact Nat.xor_self a

theorem ctDiff_go_zero : ∀ (is : List Nat) (acc : Nat) (a b : List UInt8),
    is.foldl (fun acc i => acc ||| ((a.getD i 0).toNat ^^^ (b.getD i 0).toNat)) acc = 0 ↔
      acc = 0 ∧ ∀ i ∈ is, a.getD i 0 = b.getD i 0
  | [], acc, a, b => by simp
  | i :: is, acc, a, b => by
    simp only [List.foldl_cons]
    rw [ctDiff_go_zero is _ a b, Nat.or_eq_zero_iff, nat_xor_eq_zero, UInt8.toNat_inj]
    simp only [List.mem_cons, forall_eq_or_imp]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h2, h3⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2⟩, h3⟩

theorem list_eq_of_getD (a b : List UInt8) (ha : a.length = 43) (hb : b.length = 43)
    (h : ∀ i ∈ List.range 43, a.getD i 0 = b.getD i 0) : a = b := by
  apply List.ext_getElem (by rw [ha, hb])
  intro i h1 h2
  have := h i (List.mem_range.mpr (ha ▸ h1))
  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2] using this

/-- **The fixed-step comparison is equality** (for a 43-byte encoding, what `cryptEncode256`
always gives). -/
theorem ctEq_iff (a b : List UInt8) (ha : a.length = 43) : ctEq a b = true ↔ a = b := by
  unfold ctEq ctDiff
  simp only [Bool.and_eq_true, beq_iff_eq, ha]
  rw [ctDiff_go_zero]
  constructor
  · rintro ⟨⟨⟨_, h⟩, _⟩, hb⟩
    exact list_eq_of_getD a b ha hb h
  · rintro rfl; exact ⟨⟨⟨rfl, fun _ _ => rfl⟩, trivial⟩, ha⟩

theorem foldl_cryptRound_size (p s : ByteArray) : ∀ (l : List Nat) (c : ByteArray), c.size = 32 →
    (l.foldl (cryptRound p s) c).size = 32
  | [], _, h => h
  | i :: l, c, _ => by
    simp only [List.foldl_cons]
    exact foldl_cryptRound_size p s l _ (by unfold cryptRound; exact sha_size _)

theorem sha256CryptRaw_size (pw salt : ByteArray) (r : Nat) : (sha256CryptRaw pw salt r).size = 32 := by
  unfold sha256CryptRaw; exact foldl_cryptRound_size _ _ _ _ (sha_size _)

theorem ctEq_beq (a b : List UInt8) (ha : a.length = 43) : ctEq a b = (a == b) :=
  Bool.eq_iff_iff.mpr (by rw [ctEq_iff a b ha, beq_iff_eq])

theorem checkRun_fst (users : List (Bytes × Bytes)) (u pw : Bytes) :
    (checkRun users u pw).1 =
      match (authRun users u).2.2 with
      | some e => cryptEncode256 (sha256CryptRaw (toBA pw) (toBA (authRun users u).1) (authRun users u).2.1) == e
      | none => false := by
  unfold checkRun
  simp only [sha256CryptW_fst, padChain_size _ (sha256CryptRaw_size _ _ _), beq_self_eq_true,
    Bool.true_and]
  split
  · exact ctEq_beq _ _ (cryptEncode256_length _)
  · simp

/-- The timed check decides exactly what `basicOk` decides; compiled code runs it. -/
@[csimp] theorem basicOk_eq_timed : @basicOk = @basicOkTimed := by
  funext users authz
  unfold basicOk basicOkTimed
  split
  · rename_i u p _
    by_cases hl : maxPasswordLen < p.length
    · rw [if_pos hl]
      cases users.find? (·.1 == u) with
      | none => rfl
      | some e => simp [verifyCrypt, hl]
    · rw [if_neg hl, checkRun_fst]
      unfold authRun
      rw [findUserAll_eq]
      cases users.find? (·.1 == u) with
      | none => rfl
      | some e =>
        cases hp : parseCrypt5 e.2 with
        | none => simp only [hp]; exact verifyCrypt_unparsed _ _ hp
        | some x =>
          obtain ⟨n, salt, enc⟩ := x
          simp only [hp]
          unfold verifyCrypt
          simp [hl, hp]
  · rfl

/-- The users of a user file whose stored hash this server will never accept (not `$5$`, or
outside the bounds of `parseCrypt5`). Nobody can log in as them; the IO shell can report them when
it loads the file. -/
def unusableUsers (users : List (Bytes × Bytes)) : List Bytes :=
  (users.filter fun e => (parseCrypt5 e.2).isNone).map (·.1)

/-- With `auth_basic` on, the request lacks valid credentials. `users path` reads a user file;
a missing file has no users, so every request is refused. -/
def authDenied (eff : Settings) (users : Bytes → List (Bytes × Bytes)) (authz : Option Bytes) : Bool :=
  match eff.authBasic with
  | some (some _) => !basicOk (users (eff.authUserFile.getD [])) authz
  | _ => false

/-- RFC 9110 §5.6.4 `qdtext`: HTAB, SP, `!`, `#`–`[`, `]`–`~`, obs-text (no `"`, no backslash). -/
def qdtextB (c : UInt8) : Bool :=
  c == 9 || c == 32 || c == 33 || (35 ≤ c && c ≤ 91) || (93 ≤ c && c ≤ 126) || 128 ≤ c

/-- RFC 9110 §5.6.4: the byte after the backslash of a `quoted-pair` (HTAB, SP, VCHAR, obs-text). -/
def quotedPairB (c : UInt8) : Bool := c == 9 || (32 ≤ c && c ≤ 126) || 128 ≤ c

/-- The inside of an RFC 9110 `quoted-string` (between the two `DQUOTE`s): `*( qdtext /
quoted-pair )`. Used by the specs to state that a generated quoted-string is well-formed. -/
def qsBody : Bytes → Bool
  | [] => true
  | c :: rest =>
    if c == 92 then
      match rest with
      | d :: rest' => quotedPairB d && qsBody rest'
      | [] => false
    else qdtextB c && qsBody rest

/-- What a recipient reads from the inside of a quoted-string: each `quoted-pair` `\x` is `x`. -/
def qsUnescape : Bytes → Bytes
  | [] => []
  | c :: rest =>
    if c == 92 then
      match rest with
      | d :: rest' => d :: qsUnescape rest'
      | [] => [c]
    else c :: qsUnescape rest

/-- The realm as the inside of a quoted-string (RFC 9110 §5.6.4, §11.5): quotes and control
bytes are dropped, and a backslash is sent as the quoted-pair `\\`. Without that, a realm ending in
`\` would turn the closing quote into a quoted-pair and leave the string unterminated (nginx sends
the realm as written). -/
def realmQuoted (realm : Bytes) : Bytes :=
  (realm.filter (fun c => c != 34 && fieldByteOk c)).flatMap fun c => if c == 92 then [92, 92] else [c]

/-- The `WWW-Authenticate` challenge sent with a 401 from `auth_basic`: `Basic realm="…"` with
the realm as a quoted-string (`realmQuoted`), so the header value stays one well-formed field. -/
def authChallenge (eff : Settings) : List (Bytes × Bytes) :=
  match eff.authBasic with
  | some (some realm) =>
    [(b!"WWW-Authenticate", b!"Basic realm=\"" ++ realmQuoted realm ++ b!"\"")]
  | _ => []

/-- Extra response headers an error carries beyond the base/`add_header` set: a
`WWW-Authenticate` challenge on 401 (RFC 7617), and `Allow: GET, HEAD` on 405, which RFC 9110
§15.5.6 requires every 405 to carry. -/
def errorExtraHeaders (eff : Settings) (code : Nat) : List (Bytes × Bytes) :=
  (if code == 401 then authChallenge eff else []) ++
  (if code == 405 then [(b!"Allow", b!"GET, HEAD")] else [])

/-- `route`, behind the access phase: 403 when the location's `allow`/`deny` refuse the client
(`v.client`), else 401 when `auth_basic` requires credentials and they are missing or wrong. The
address check comes first, as with nginx's default `satisfy all`: a refused client gets 403
whatever credentials it sends. -/
def routeAuth (h : HttpConf) (sv : Server) (req : Request) (v : Vars) (np : NPath)
    (users : Bytes → List (Bytes × Bytes)) (authz : Option Bytes) : Step :=
  let l := (selectLocation sv.locations np.uri).getD defaultLocation
  if sv.ret.isNone && l.ret.isNone && accessDenied (effective h sv l) v.client then .done (.error 403)
  else if sv.ret.isNone && l.ret.isNone && authDenied (effective h sv l) users authz then .done (.error 401)
  else route h sv req v np

end LeanNginx
