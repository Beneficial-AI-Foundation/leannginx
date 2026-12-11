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

-- Vectors from `openssl passwd -5`, evaluated at build time by the compiled code (the kernel
-- checks Drepper's `rounds=1000` vector, `Spec.verifyCrypt_drepper_rounds1000`; 5,000 rounds are
-- more than it is worth): short password, 16-byte salt, password longer than one digest, wrong
-- password.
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
`parseCrypt5` accepts). Every check against this file hashes exactly this many rounds
(`authRuns_rounds`). -/
def fileRounds (users : List (Bytes × Bytes)) : Nat :=
  (users.filterMap fun e => (parseCrypt5 e.2).map (·.1)).foldl max 1000

/-- The salt of the padding runs: 16 bytes, as long as the longest salt `parseCrypt5` accepts. -/
def dummySalt : Bytes := b!"lnginx.dummysalt"

/-- SHA-256-crypt continued by `extra` rounds: the hash after `rounds` rounds (`sha256CryptRaw`,
`cryptPadded_fst`) and the state after `extra` more rounds of the same kind (same password and
salt sequences). The padding costs what `extra` more rounds of this run cost, without a second
setup (the setup hashes the password `pw.length` times, the costly part for a long password). -/
def cryptPadded (pw salt : ByteArray) (rounds extra : Nat) : ByteArray × ByteArray :=
  let b := sha (pw ++ salt ++ pw)
  let a := sha (pw ++ salt ++ cycleTo b pw.size ++ bitParts b pw 64 pw.size)
  let p := cycleTo (sha (repeatB pw pw.size)) pw.size
  let s := cycleTo (sha (repeatB salt (16 + (a.get! 0).toNat))) salt.size
  let r := (List.range rounds).foldl (cryptRound p s) a
  (r, (List.range extra).foldl (cryptRound p s) r)

theorem cryptPadded_fst (pw salt : ByteArray) (rounds extra : Nat) :
    (cryptPadded pw salt rounds extra).1 = sha256CryptRaw pw salt rounds := rfl

/-- The one SHA-256-crypt run the check makes for user name `u`, as (salt, rounds, expected
encoding, padding rounds): for a user with a usable hash of `n` rounds, that hash's run and
`fileRounds users - n` padding rounds; for an unknown user or an unusable hash, a run with the
padding salt of `fileRounds users` rounds and no padding. A run without an expected encoding never
matches. Either way: one setup and `fileRounds users` rounds (`authRun_rounds`). -/
def authRun (users : List (Bytes × Bytes)) (u : Bytes) : Bytes × Nat × Option Bytes × Nat :=
  match users.find? (·.1 == u) with
  | some e =>
    match parseCrypt5 e.2 with
    | some (n, salt, enc) => (salt, n, some enc, fileRounds users - n)
    | none => (dummySalt, fileRounds users, none, 0)
  | none => (dummySalt, fileRounds users, none, 0)

/-- The run: hash `pw` with the run's salt and rounds, then its padding rounds. It matches when
the encoding is the expected one; a run without one never matches (an encoding is never empty,
`cryptEncode256_length`). The padding's encoding is computed first (`padDone`, always true), so the
padding rounds are hashed whatever the answer. -/
def runMatches (pw : Bytes) (r : Bytes × Nat × Option Bytes × Nat) : Bool :=
  let hp := cryptPadded (toBA pw) (toBA r.1) r.2.1 r.2.2.2
  let padDone := !(cryptEncode256 hp.2).isEmpty
  let enc := cryptEncode256 hp.1
  match r.2.2.1 with
  | some e => padDone && enc == e
  | none => padDone && enc.isEmpty

/-- `basicOk` as it runs: a password longer than `maxPasswordLen` is refused before any hashing,
for every user name; otherwise the one run of `authRun` is computed. For every user name, known
or not, with a usable hash or not, that is one SHA-256-crypt setup and `fileRounds users` rounds
(`authRun_rounds`), so the work does not tell which users exist.
What this does **not** give (time is not modelled; only the runs and rounds are):
* A round's cost also depends on the salt's length (the padding salt has 16 bytes, the length
  `openssl passwd -5` and `mkpasswd` use; a stored hash with a shorter salt is cheaper per round).
* SHA-256 and the comparison of the encoded hash (`==` on lists) are not constant time.
* Every check costs the file's largest rounds: a user stored with `rounds=500000` makes every
  request to that location cost 500,000 rounds. -/
def basicOkTimed (users : List (Bytes × Bytes)) (authz : Option Bytes) : Bool :=
  match authz.bind basicCreds with
  | some (u, p) =>
    if maxPasswordLen < p.length then false
    else runMatches p (authRun users u)
  | none => false

theorem cryptEncode256_isEmpty (c : ByteArray) : (cryptEncode256 c).isEmpty = false := by
  cases h : cryptEncode256 c with
  | nil => have := cryptEncode256_length c; rw [h] at this; cases this
  | cons _ _ => rfl

theorem runMatches_pad (pw salt : Bytes) (n k : Nat) : runMatches pw (salt, n, none, k) = false := by
  simp [runMatches, cryptEncode256_isEmpty]

theorem runMatches_some (pw salt enc : Bytes) (n k : Nat) :
    runMatches pw (salt, n, some enc, k) =
      (cryptEncode256 (sha256CryptRaw (toBA pw) (toBA salt) n) == enc) := by
  simp [runMatches, cryptEncode256_isEmpty, cryptPadded_fst]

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
    · rw [if_neg hl]
      unfold authRun
      cases users.find? (·.1 == u) with
      | none => simp [runMatches_pad]
      | some e =>
        cases hp : parseCrypt5 e.2 with
        | none =>
          simp only [hp, runMatches_pad, Option.any_some]
          exact verifyCrypt_unparsed _ _ hp
        | some x =>
          obtain ⟨n, salt, enc⟩ := x
          simp only [hp, runMatches_some, Option.any_some]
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
