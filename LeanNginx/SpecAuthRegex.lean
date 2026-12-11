import LeanNginx.Spec
import LeanNginx.Proofs.Auth
import LeanNginx.Proofs.RegexLiteral
import LeanNginx.Proofs.RegexRepeat
import LeanNginx.Proofs.RegexSize
import LeanNginx.Proofs.RegexCase
import LeanNginx.Proofs.CryptVector.Drepper
import LeanTLS.Spec.Kernel
/-!
# leannginx specification: Basic authentication and location regexes, in depth

Specs for `auth_basic` (`Auth.lean`, `Crypt.lean`) and the translation of nginx regex syntax
(`Regex.lean`) beyond those in `Spec.lean`: SHA-256-crypt checked by the kernel on Drepper's
vector, completeness of the credential check, base64, the user file, stored-hash bounds; regex
anchors (with PCRE's `$`), alternation, literals, repetition, classes, refused syntax and the
compiled-size cap.
-/

set_option linter.unusedSimpArgs false

namespace LeanNginx.Spec
open LeanNginx LeanNginx.Proofs

/-! ## SHA-256 and SHA-256-crypt (nginx-tests: `auth_basic.t`) -/

/-- FIPS 180-4 example: SHA-256 of the empty message (LeanTLS's kernel-checked vector, about the
`sha` that `auth_basic` uses). -/
theorem sha_fips_empty :
    sha ByteArray.empty =
    LeanTLS.ofHex "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855" :=
  LeanTLS.Spec.sha256_empty

/-- FIPS 180-4 example: SHA-256 of `abc`. -/
theorem sha_fips_abc :
    sha (LeanTLS.ofString "abc") =
    LeanTLS.ofHex "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad" :=
  LeanTLS.Spec.sha256_abc

/-- FIPS 180-4 example: a 56-byte message, whose padding spills into a second block. -/
theorem sha_fips_two_block :
    sha (LeanTLS.ofString "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq") =
    LeanTLS.ofHex "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1" :=
  LeanTLS.Spec.sha256_two_block

/-- The stored hash of Drepper's `rounds=1000` vector (as glibc writes it for `rounds=10`). -/
def drepperHash : Bytes := b!"$5$rounds=1000$roundstoolow$yfvwcWrQ8l/K0DAWyuPMDNHpIVlTQebY9l/gL972bIC"
def drepperPassword : Bytes := b!"the minimum number is still observed"

theorem drepper_parse :
    parseCrypt5 drepperHash = some (1000, b!"roundstoolow", b!"yfvwcWrQ8l/K0DAWyuPMDNHpIVlTQebY9l/gL972bIC") := by
  decide +kernel

theorem drepper_encode :
    cryptEncode256 (sha256CryptRaw (toBA drepperPassword) (toBA b!"roundstoolow") 1000) =
      b!"yfvwcWrQ8l/K0DAWyuPMDNHpIVlTQebY9l/gL972bIC" := by
  have hpw : toBA drepperPassword = CryptVector.PW := rfl
  have hs : toBA b!"roundstoolow" = CryptVector.SALT := rfl
  rw [hpw, hs, CryptVector.drepper_rounds1000_raw]
  decide +kernel

/-- **SHA-256-crypt is checked by the kernel**, not only by `#guard`: Drepper's reference vector
(`rounds=1000`, password `the minimum number is still observed`, salt `roundstoolow`) verifies.
Every SHA-256 block and every one of the 1000 rounds is evaluated by `decide +kernel`
(`Proofs/CryptVector/`). Together with `verifyCrypt_drepper_other` this pins `verifyCrypt` to
the real algorithm on this input: a wrong implementation of SHA-256 or of any step of
SHA-256-crypt would fail the build. -/
theorem verifyCrypt_drepper_rounds1000 : verifyCrypt drepperHash drepperPassword = true := by
  unfold verifyCrypt
  simp only [show ¬ (maxPasswordLen < drepperPassword.length) by decide, ↓reduceIte, drepper_parse]
  rw [drepper_encode]
  decide

/-- The same password against the same salt and rounds with any other 43-character hash is
refused: the check compares the computed hash, it does not accept everything. -/
theorem verifyCrypt_drepper_other (enc : Bytes) (he : enc ≠ b!"yfvwcWrQ8l/K0DAWyuPMDNHpIVlTQebY9l/gL972bIC")
    (hp : parseCrypt5 (b!"$5$rounds=1000$roundstoolow$" ++ enc) = some (1000, b!"roundstoolow", enc)) :
    verifyCrypt (b!"$5$rounds=1000$roundstoolow$" ++ enc) drepperPassword = false := by
  unfold verifyCrypt
  simp only [show ¬ (maxPasswordLen < drepperPassword.length) by decide, ↓reduceIte, hp]
  rw [drepper_encode]
  simpa using fun h => he h.symm

/-! ## Base64 (RFC 4648) and the `Authorization` header (RFC 7617) -/

/-- **Base64 decoding inverts encoding**, for every byte string. -/
theorem b64_roundtrip (s : Bytes) : b64Decode (b64Encode s) = some s := b64Decode_encode s

/-- A base64 text of length 1 mod 4 (after dropping trailing `=`) is refused, as in nginx. -/
theorem b64_len_mod4_refused (s : Bytes)
    (h : (s.reverse.dropWhile (· == 61)).reverse.length % 4 = 1) : b64Decode s = none :=
  b64Decode_len_mod4 s h

/-- RFC 7617 §2's example, and nginx's leniency: missing padding and extra `=` are accepted,
a length of 1 mod 4 and a byte outside the alphabet are not. -/
theorem vector_b64 :
    b64Encode b!"Aladdin:open sesame" = b!"QWxhZGRpbjpvcGVuIHNlc2FtZQ==" ∧
    b64Decode b!"QWxhZGRpbjpvcGVuIHNlc2FtZQ==" = some b!"Aladdin:open sesame" ∧
    b64Decode b!"QUI" = some b!"AB" ∧
    b64Decode b!"QUJD===" = some b!"ABC" ∧
    b64Decode b!"QUJDR" = none ∧
    b64Decode b!"QU*D" = none ∧
    b64Decode b!"QU=D" = none := by
  decide +kernel

/-- **The header a client builds is understood**: `Basic ` followed by the base64 of
`user:password` decodes to that user and password, for every user name without `:` and every
password (RFC 7617 §2). -/
theorem basicCreds_encode (u p : Bytes) (hu : 58 ∉ u) :
    basicCreds (b!"Basic " ++ b64Encode (u ++ 58 :: p)) = some (u, p) := by
  have hne : b64Encode (u ++ 58 :: p) ≠ [] := by
    intro h
    have := b64Decode_encode (u ++ 58 :: p)
    rw [h] at this
    simp [b64Decode, b64Groups] at this
  have hnw := b64Encode_not_ws (u ++ 58 :: p)
  have htrim : trimWS (b!"Basic " ++ b64Encode (u ++ 58 :: p)) = b!"Basic " ++ b64Encode (u ++ 58 :: p) := by
    apply trimWS_id
    · intro c hc; simp at hc; subst hc; rfl
    · intro c hc
      rw [List.getLast?_append] at hc
      cases hl : (b64Encode (u ++ 58 :: p)).getLast? with
      | none => exact absurd (List.getLast?_eq_none_iff.mp hl) hne
      | some x => rw [hl] at hc; simp at hc; subst hc; exact hnw x (List.mem_of_getLast? hl)
  have htrim2 : trimWS (b64Encode (u ++ 58 :: p)) = b64Encode (u ++ 58 :: p) := by
    apply trimWS_id
    · intro c hc; exact hnw c (List.mem_of_mem_head? hc)
    · intro c hc; exact hnw c (List.mem_of_getLast? hc)
  unfold basicCreds
  rw [htrim]
  have hsp : splitFirst 32 (b!"Basic " ++ b64Encode (u ++ 58 :: p)) =
      (b!"Basic", some (b64Encode (u ++ 58 :: p))) := by
    simp [splitFirst]
  rw [hsp]
  simp only [htrim2, b64Decode_encode, Option.map_some, splitFirst_append 58 u p hu]
  rfl

/-! ## The user file -/

/-- **No user name or stored hash read from a user file contains `:`, LF or CR.** -/
theorem parseUsers_fields (f : Bytes) : ∀ e ∈ parseUsers f,
    (58 ∉ e.1 ∧ 10 ∉ e.1 ∧ 13 ∉ e.1) ∧ (58 ∉ e.2 ∧ 10 ∉ e.2 ∧ 13 ∉ e.2) :=
  parseUsers_clean f

/-- htpasswd lines: comments, blank lines and CRLF endings; the hash ends at `:` (a comment field)
or at a CR, as in nginx; a user name with a CR is dropped. -/
theorem vector_parseUsers :
    parseUsers b!"alice:$5$s$h:Alice A.\r\n# admin\n\nbob:$5$t$g\rjunk\nca\rrol:$5$u$f\n" =
      [(b!"alice", b!"$5$s$h"), (b!"bob", b!"$5$t$g")] := by
  decide +kernel

/-- The users nobody can log in as are exactly those whose stored hash this server refuses. -/
theorem unusableUsers_iff (users : List (Bytes × Bytes)) (u : Bytes) :
    u ∈ unusableUsers users ↔ ∃ h, (u, h) ∈ users ∧ parseCrypt5 h = none := by
  simp only [unusableUsers, List.mem_map, List.mem_filter, Option.isNone_iff_eq_none]
  constructor
  · rintro ⟨⟨u', h⟩, ⟨hm, hp⟩, rfl⟩; exact ⟨h, hm, hp⟩
  · rintro ⟨h, hm, hp⟩; exact ⟨(u, h), ⟨hm, hp⟩, rfl⟩

/-! ## Stored hashes -/

/-- **Stored hashes are used only within glibc's bounds**: rounds 1000‥999999999, salt of at most
16 bytes. A hash outside them never matches in nginx (glibc writes the clamped rounds and the
cut salt into its output), and here it is refused for every password (`verifyCrypt_unparsed`). -/
theorem parseCrypt5_glibc_bounds (h : Bytes) (r : Nat) (s e : Bytes) (hp : parseCrypt5 h = some (r, s, e)) :
    1000 ≤ r ∧ r ≤ 999999999 ∧ s.length ≤ 16 :=
  parseCrypt5_bounds h r s e hp

/-- A stored hash that does not parse refuses every password. -/
theorem verifyCrypt_refuses_unparsed (h pw : Bytes) (hp : parseCrypt5 h = none) :
    verifyCrypt h pw = false :=
  verifyCrypt_unparsed h pw hp

/-- Fail-closed parsing: `rounds=10` as stored (glibc would have written `rounds=1000`), a
non-canonical `rounds=01000`, rounds above the maximum, a 17-byte salt and a non-`$5$` hash are
refused; the bounds themselves and a 16-byte salt are accepted. -/
theorem vector_parseCrypt5 :
    parseCrypt5 b!"$5$rounds=10$roundstoolow$yfvwcWrQ8l/K0DAWyuPMDNHpIVlTQebY9l/gL972bIC" = none ∧
    parseCrypt5 b!"$5$rounds=01000$roundstoolow$x" = none ∧
    parseCrypt5 b!"$5$rounds=1000000000$abc$x" = none ∧
    parseCrypt5 b!"$5$rounds=999999999$abc$x" = some (999999999, b!"abc", b!"x") ∧
    parseCrypt5 b!"$5$saltstringsaltstr$x" = none ∧
    parseCrypt5 b!"$5$saltstringsaltst$x" = some (5000, b!"saltstringsaltst", b!"x") ∧
    parseCrypt5 b!"$5$rounds=1000$abc$x" = some (1000, b!"abc", b!"x") ∧
    parseCrypt5 b!"$1$abc$x" = none ∧
    parseCrypt5 b!"{SHA}qUqP5cyxm6YcTAhz05Hph5gvu9M=" = none := by
  decide +kernel

/-! ## The access check -/

/-- **`basicOk` decides exactly nginx's rule** (sound and complete): accepted iff the header
decodes to `(u, p)`, the user file has an entry `(u, h)` with no earlier entry for `u`, and `p`
verifies against `h`. An implementation that refused everyone would not satisfy this. -/
theorem basicOk_exact (users : List (Bytes × Bytes)) (authz : Option Bytes) :
    basicOk users authz = true ↔
      ∃ v u p h pre post, authz = some v ∧ basicCreds v = some (u, p) ∧
        users = pre ++ (u, h) :: post ∧ (∀ e ∈ pre, e.1 ≠ u) ∧ verifyCrypt h p = true :=
  basicOk_iff users authz

/-- **Completeness of `auth_basic`**: a client that sends `Basic base64(user:password)` for the
first entry of `user` in the user file, with a password that verifies, is let in. -/
theorem basicOk_client (users : List (Bytes × Bytes)) (u p h : Bytes) (hu : 58 ∉ u)
    (hf : users.find? (·.1 == u) = some (u, h)) (hv : verifyCrypt h p = true) :
    basicOk users (some (b!"Basic " ++ b64Encode (u ++ 58 :: p))) = true :=
  basicOk_complete users _ u p h (basicCreds_encode u p hu) hf hv

/-- End to end on Drepper's vector: a client sending the right password for a user whose stored
hash is Drepper's is accepted (every SHA-256 step kernel-checked). -/
theorem basicOk_drepper (post : List (Bytes × Bytes)) :
    basicOk ((b!"alice", drepperHash) :: post)
      (some (b!"Basic " ++ b64Encode (b!"alice" ++ 58 :: drepperPassword))) = true :=
  basicOk_client _ _ _ _ (by decide) (by simp) verifyCrypt_drepper_rounds1000

/-- Only the first line of a user name counts (as in nginx): a later line with the same name is
never consulted, so a stale duplicate cannot be used to log in. -/
theorem vector_basicOk_first_entry :
    basicOk [(b!"alice", b!"{SHA}x"), (b!"alice", drepperHash)]
      (some (b!"Basic " ++ b64Encode (b!"alice" ++ 58 :: drepperPassword))) = false := by
  decide +kernel

/-! ## The same hashing work for every user name -/

theorem foldl_max_ge_init (l : List Nat) (a : Nat) : a ≤ l.foldl max a := by
  induction l generalizing a with
  | nil => exact Nat.le_refl a
  | cons x xs ih => exact Nat.le_trans (Nat.le_max_left a x) (ih (max a x))

theorem foldl_max_ge_mem (l : List Nat) (a n : Nat) (h : n ∈ l) : n ≤ l.foldl max a := by
  induction l generalizing a with
  | nil => cases h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with rfl | hm
    · exact Nat.le_trans (Nat.le_max_right a n) (foldl_max_ge_init xs _)
    · exact ih _ hm

/-- **The salt buffer of the setup is small.** `sha256CryptRaw` repeats the salt (at most 16
bytes, `parseCrypt5_glibc_bounds`) `16 + a₀` times, `a₀` a byte: at most 4,336 bytes. -/
theorem saltWork_bounded (salt : Bytes) (k : Nat) (hs : salt.length ≤ 16) (hk : k < 256) :
    (repeatB (toBA salt) (16 + k)).size ≤ 16 * 271 := by
  rw [repeatB_size]
  have : (toBA salt).size = salt.length := by
    show salt.toArray.size = salt.length
    simp
  rw [this]
  have h1 : 16 + k ≤ 271 := by omega
  exact Nat.mul_comm (16 + k) salt.length ▸ Nat.mul_le_mul hs h1

/-- **The work hashed does not depend on the user name.** Whatever user name a request sends
(one with an entry, one without, one whose stored hash is unusable), the check `basicOk` makes
(`basicOkTimed`, its compiled form) is one SHA-256-crypt run (`authRun`: one setup) whose rounds
plus padding rounds are exactly `fileRounds users`, the largest `rounds` of the file (at least
1000), with a salt of at most 16 bytes. So neither the number of runs nor the number of rounds
tells whether a user exists. Not covered: per-round cost (it depends on the salt's length: the
padding salt has 16 bytes) and wall-clock time, which is not modelled. -/
theorem authRun_rounds (users : List (Bytes × Bytes)) (u : Bytes) :
    (authRun users u).2.1 + (authRun users u).2.2.2 = fileRounds users ∧
    (authRun users u).1.length ≤ 16 := by
  unfold authRun
  split
  · rename_i e he
    split
    · rename_i n salt enc hp
      have hmem : e ∈ users := List.mem_of_find?_eq_some he
      have hn : n ≤ fileRounds users := by
        unfold fileRounds
        apply foldl_max_ge_mem
        exact List.mem_filterMap.mpr ⟨e, hmem, by simp [hp]⟩
      have hs := (parseCrypt5_glibc_bounds e.2 n salt enc hp).2.2
      simp only
      omega
    · simp only; exact ⟨rfl, by decide⟩
  · simp only; exact ⟨rfl, by decide⟩

/-- **Every check costs between 1000 and the file's largest rounds**: no request makes the
server hash more rounds than the most expensive entry of the file (and `parseCrypt5` caps an
entry at 999,999,999, R16). -/
theorem fileRounds_bounds (users : List (Bytes × Bytes)) :
    1000 ≤ fileRounds users ∧
    ∀ e ∈ users, ∀ n s c, parseCrypt5 e.2 = some (n, s, c) → n ≤ fileRounds users :=
  ⟨foldl_max_ge_init _ _, fun e he n s c hp =>
    foldl_max_ge_mem _ _ _ (List.mem_filterMap.mpr ⟨e, he, by simp [hp]⟩)⟩

/-- **The compiled check refuses an over-long password before any hashing, and otherwise
computes the one run of `authRun`.** -/
theorem basicOkTimed_runs (users : List (Bytes × Bytes)) (authz : Option Bytes) (u p : Bytes)
    (h : authz.bind basicCreds = some (u, p)) :
    basicOkTimed users authz =
      if maxPasswordLen < p.length then false
      else runMatches p (authRun users u) := by
  unfold basicOkTimed; rw [h]

/-! ## Location regexes: anchors and alternation (nginx-tests: `http_location.t`) -/

/-- **Anchors, as PCRE**: an alternative compiles to a regex that matches `pre ++ mid ++ post`
where its body (without `^`/`$`) matches `mid`; `pre` must be empty when it starts with `^`;
`post` must be empty *or a single newline* when it ends with an unescaped `$` (PCRE's `$` without
`DOLLAR_ENDONLY`, which is how nginx compiles location regexes). Without `^`/`$` they are free. -/
theorem regex_anchors (ci : Bool) (pat : Bytes) (r : Re) (h : compileAlt ci pat = .ok r) :
    ∃ core, parseAlt ci (4 * (altBody pat).length + 4) (altBody pat) = .ok (core, []) ∧
      ∀ s, Matches r s ↔ ∃ pre mid post, s = pre ++ mid ++ post ∧ Matches core mid ∧
        (startAnchored pat = true → pre = []) ∧ (endAnchored pat = true → post = [] ∨ post = [10]) :=
  compileAlt_spec ci pat r h

/-- Without `^`, a match may start anywhere. -/
theorem regex_unanchored_start (ci : Bool) (pat : Bytes) (r : Re) (h : compileAlt ci pat = .ok r)
    (hs : startAnchored pat = false) (s pre : Bytes) (hm : Matches r s) : Matches r (pre ++ s) :=
  compileAlt_unanchored_start ci pat r h hs s pre hm

/-- Without `$`, a match may end anywhere. -/
theorem regex_unanchored_end (ci : Bool) (pat : Bytes) (r : Re) (h : compileAlt ci pat = .ok r)
    (he : endAnchored pat = false) (s post : Bytes) (hm : Matches r s) : Matches r (s ++ post) :=
  compileAlt_unanchored_end ci pat r h he s post hm

/-- **Top-level alternation**: a compiled regex matches exactly what one of its top-level
alternatives, compiled with its own anchors, matches. -/
theorem regex_alternation (ci : Bool) (p : Bytes) (r : Re) (h : compileRegex ci p = .ok r) (s : Bytes) :
    Matches r s ↔ ∃ q ∈ splitTopAlts p, ∃ r', compileAlt ci q = .ok r' ∧ Matches r' s :=
  compileRegex_alts ci p r h s

/-- PCRE's `$` matches before a final newline: `GET /admin%0A` has `$uri` = `/admin` + LF, and
nginx selects `location ~ ^/admin$` (and its `auth_basic`) for it; so does this server. Only one
final newline is allowed. `\$` is a literal dollar, `\\$` a backslash then the anchor. -/
theorem vector_regex_dollar :
    (compileRegex false b!"^/admin$").toOption.map (regexMatches · b!"/admin\n") = some true ∧
    (compileRegex false b!"^/admin$").toOption.map (regexMatches · b!"/admin") = some true ∧
    (compileRegex false b!"^/admin$").toOption.map (regexMatches · b!"/admin\n\n") = some false ∧
    (compileRegex false b!"^/admin$").toOption.map (regexMatches · b!"/admin\nx") = some false ∧
    (compileRegex true b!"\\.php$").toOption.map (regexMatches · b!"/x.PHP\n") = some true ∧
    (compileRegex false b!"^/a\\$").toOption.map (regexMatches · b!"/a$") = some true ∧
    (compileRegex false b!"^/a\\\\$").toOption.map (regexMatches · b!"/a\\") = some true := by
  decide +kernel

/-! ## Literal patterns -/

theorem foldCase_false : foldCase false = id := by funext c; rfl
theorem foldCase_true : foldCase true = toLower := by funext c; rfl

/-- **A regex without metacharacters matches exactly the URIs containing it** (`location ~`). -/
theorem regex_literal (p : Bytes) (hp : ∀ c ∈ p, isRegexMeta c = false) (r : Re)
    (h : compileRegex false p = .ok r) (s : Bytes) :
    Matches r s ↔ ∃ a b, s = a ++ p ++ b := by
  rw [compileRegex_literal_core false p hp r h s, foldCase_false]
  simp only [List.map_id]
  constructor
  · rintro ⟨a, m, b, rfl, rfl⟩; exact ⟨a, b, rfl⟩
  · rintro ⟨a, b, rfl⟩; exact ⟨a, p, b, rfl, rfl⟩

/-- **With `~*`, the URIs containing it ignoring ASCII case.** -/
theorem regex_literal_ci (p : Bytes) (hp : ∀ c ∈ p, isRegexMeta c = false) (r : Re)
    (h : compileRegex true p = .ok r) (s : Bytes) :
    Matches r s ↔ ∃ a m b, s = a ++ m ++ b ∧ lowerB m = lowerB p := by
  rw [compileRegex_literal_core true p hp r h s, foldCase_true]
  rfl

/-- **`^literal$` matches exactly the literal**, or the literal followed by one newline (PCRE's
`$`). -/
theorem regex_literal_anchored (p : Bytes) (hp : ∀ c ∈ p, isRegexMeta c = false) (r : Re)
    (h : compileRegex false (94 :: p ++ [36]) = .ok r) (s : Bytes) :
    Matches r s ↔ s = p ∨ s = p ++ [10] := by
  rw [compileRegex_literal_anchored_core false p hp r h s, foldCase_false]
  simp only [List.map_id]
  constructor
  · rintro ⟨m, post, rfl, rfl, rfl | rfl⟩
    · left; simp
    · right; rfl
  · rintro (rfl | rfl)
    · exact ⟨s, [], by simp, rfl, Or.inl rfl⟩
    · exact ⟨p, [10], rfl, rfl, Or.inr rfl⟩

/-! ## Case-insensitive regexes (`location ~*`) -/

/-- **`~*` ignores ASCII case, for every pattern**: a regex compiled case-insensitively matches a
URI iff it matches the URI lower-cased. (Every class the parser builds under `~*` is closed under
ASCII case, `parse_closed`, including ranges such as `[X-c]` that straddle the letters.) -/
theorem regex_ci_lower (p : Bytes) (r : Re) (h : compileRegex true p = .ok r) (s : Bytes) :
    Matches r s ↔ Matches r (lowerB s) :=
  compileRegex_ci_lower p r h s

/-- So two URIs that differ only in ASCII case select the same `~*` location. -/
theorem regex_ci_same (p : Bytes) (r : Re) (h : compileRegex true p = .ok r) (s t : Bytes)
    (hst : lowerB s = lowerB t) : Matches r s ↔ Matches r t := by
  rw [regex_ci_lower p r h s, regex_ci_lower p r h t, hst]

/-! ## Repetition and classes -/

/-- `a*`: any number of pieces each matched by `a`. -/
theorem regex_star (a : Re) (s : Bytes) :
    Matches (.star a) s ↔ ∃ ws : List Bytes, (∀ w ∈ ws, Matches a w) ∧ s = ws.flatten :=
  star_iff a s

/-- `a{n}`: exactly `n` pieces. -/
theorem regex_repeat (a : Re) (n : Nat) (s : Bytes) :
    Matches (boundedRe a n (some n)) s ↔
      ∃ ws : List Bytes, ws.length = n ∧ (∀ w ∈ ws, Matches a w) ∧ s = ws.flatten := by
  rw [boundedRe_some_iff a n n (Nat.le_refl n)]
  constructor
  · rintro ⟨ws, h1, h2, h3, h4⟩; exact ⟨ws, Nat.le_antisymm h2 h1, h3, h4⟩
  · rintro ⟨ws, h1, h3, h4⟩; exact ⟨ws, h1 ▸ Nat.le_refl _, h1 ▸ Nat.le_refl _, h3, h4⟩

/-- `a{n,m}`: between `n` and `m` pieces (the parser refuses `m < n`, `vector_regex_quantifiers`). -/
theorem regex_bounded (a : Re) (n m : Nat) (hnm : n ≤ m) (s : Bytes) :
    Matches (boundedRe a n (some m)) s ↔
      ∃ ws : List Bytes, n ≤ ws.length ∧ ws.length ≤ m ∧ (∀ w ∈ ws, Matches a w) ∧ s = ws.flatten :=
  boundedRe_some_iff a n m hnm s

/-- `a{n,}`: at least `n` pieces. -/
theorem regex_at_least (a : Re) (n : Nat) (s : Bytes) :
    Matches (boundedRe a n none) s ↔
      ∃ ws : List Bytes, n ≤ ws.length ∧ (∀ w ∈ ws, Matches a w) ∧ s = ws.flatten :=
  boundedRe_none_iff a n s

/-- `\d`, `\w`, `\s` are exactly their ASCII sets (PCRE2 without UCP). -/
theorem regex_escape_classes (x : UInt8) :
    CClass.mem ⟨false, digitR⟩ x = isDigit x ∧
    CClass.mem ⟨false, wordR⟩ x = (isDigit x || isAlpha x || x == 95) ∧
    CClass.mem ⟨false, spaceR⟩ x = (x == 32 || (9 ≤ x && x ≤ 13)) :=
  ⟨digitR_mem x, wordR_mem x, spaceR_mem x⟩

/-- **POSIX classes `[:name:]`** are their ASCII definitions (`posixSpec`); any other name is
refused. -/
theorem regex_posix_classes (name : Bytes) :
    (name ∈ posixNames → ∃ rs, posixClass name = some rs ∧
      ∀ x, CClass.mem ⟨false, rs⟩ x = posixSpec name x) ∧
    (name ∉ posixNames → posixClass name = none) :=
  posixClass_spec name

/-- POSIX classes inside `[...]` (also next to other members, and with `|` inside, which does not
split the pattern); unknown, negated or collating forms are refused instead of being misread as
a set plus a literal `]`. -/
theorem vector_regex_posix :
    (compileRegex false b!"^/[[:alpha:]]+$").toOption.map (regexMatches · b!"/abcXYZ") = some true ∧
    (compileRegex false b!"^/[[:alpha:]]+$").toOption.map (regexMatches · b!"/ab]") = some false ∧
    (compileRegex false b!"^/[[:digit:]_]+$").toOption.map (regexMatches · b!"/12_3") = some true ∧
    (compileRegex false b!"^/[[:alpha:]|x]$").toOption.map (regexMatches · b!"/|") = some true ∧
    (compileRegex true b!"^/[[:upper:]]$").toOption.map (regexMatches · b!"/a") = some true ∧
    (compileRegex false b!"^/[a[]$").toOption.map (regexMatches · b!"/[") = some true ∧
    (compileRegex false b!"[[:foo:]]").toOption.isNone = true ∧
    (compileRegex false b!"[[:^alpha:]]").toOption.isNone = true ∧
    (compileRegex false b!"[[.a.]]").toOption.isNone = true ∧
    (compileRegex false b!"[[=a=]]").toOption.isNone = true := by
  decide +kernel

/-- Ranges whose ends are escapes work as in PCRE (`[!-\]]`, `[\]-a]`, `[]-a]`); a range with a
set at an end (`[\w-.]`, `[a-\d]`) is an error, as in PCRE2; `-` first or last is literal. -/
theorem vector_regex_class_ranges :
    (compileRegex false b!"^[!-\\]]$").toOption.map (regexMatches · b!"]") = some true ∧
    (compileRegex false b!"^[!-\\]]$").toOption.map (regexMatches · b!"A") = some true ∧
    (compileRegex false b!"^[\\]-a]$").toOption.map (regexMatches · b!"_") = some true ∧
    (compileRegex false b!"^[\\]-a]$").toOption.map (regexMatches · b!"-") = some false ∧
    (compileRegex false b!"^[]-a]$").toOption.map (regexMatches · b!"^") = some true ∧
    (compileRegex false b!"^[\\w-]$").toOption.map (regexMatches · b!"-") = some true ∧
    (compileRegex false b!"^[-a]$").toOption.map (regexMatches · b!"-") = some true ∧
    (compileRegex false b!"^[a\\-z]$").toOption.map (regexMatches · b!"b") = some false ∧
    (compileRegex false b!"[\\w-.]").toOption.isNone = true ∧
    (compileRegex false b!"[a-\\d]").toOption.isNone = true := by
  decide +kernel

/-- Quantifiers: `{n,m}` with `m < n` is an error (PCRE: "numbers out of order"), and so is
`{,m}` (its meaning changed in PCRE2 10.43); a `{` that starts no quantifier is a literal. -/
theorem vector_regex_quantifiers :
    (compileRegex false b!"a{3,2}").toOption.isNone = true ∧
    (compileRegex false b!"a{,2}").toOption.isNone = true ∧
    (compileRegex false b!"^a{2}$").toOption.map (regexMatches · b!"aa") = some true ∧
    (compileRegex false b!"^a{2,}$").toOption.map (regexMatches · b!"aaaa") = some true ∧
    (compileRegex false b!"^a{x}$").toOption.map (regexMatches · b!"a{x}") = some true := by
  decide +kernel

/-! ## Refused syntax and the size cap -/

/-- **An escaped letter or digit with a PCRE meaning we do not implement is always an error**
(`\b`, `\x`, `\A`, `\z`, `\p`, `\0`, …), outside a class … -/
theorem regex_escape_refused_atom (ci : Bool) (n : Nat) (c : UInt8) (rest : Bytes)
    (hu : escUnsupported c = true) (hr : escRanges c = none) :
    ∃ e, parseAtom ci (n + 1) (92 :: c :: rest) = .error e :=
  parseAtom_unsupported_escape ci n c rest hu hr

/-- … and inside `[...]`. -/
theorem regex_escape_refused_class (n : Nat) (first : Bool) (c : UInt8) (rest : Bytes)
    (acc : List (UInt8 × UInt8)) (hu : escUnsupported c = true) (hr : escRanges c = none) :
    ∃ e, parseClassBody (n + 1) first (92 :: c :: rest) acc = .error e :=
  parseClassBody_unsupported_escape n first c rest acc hu hr

/-- **Every compiled regex has at most `maxReSize` (10,000) nodes**, so nested counted
repetition cannot make the matcher's term huge; bigger patterns are configuration errors. -/
theorem regex_size_cap (ci : Bool) (p : Bytes) (r : Re) (h : compileRegex ci p = .ok r) :
    r.size ≤ maxReSize :=
  compileRegex_size ci p r h

/-- **One matching step at most doubles the square of the size**: the derivative the matcher
takes for each URI byte has at most `2 · size²` nodes. With `regex_size_cap`, the first step on
any URI works on at most 2·10⁸ nodes. The bound over many steps is `regex_finite_states`
(`SpecRouting.lean`): the state after any input is one of finitely many, of at most
`stateBound` nodes. -/
theorem regex_deriv_size (x : UInt8) (r : Re) : (r.deriv x).size ≤ 2 * r.size * r.size :=
  deriv_size x r

/-- `((a{255}){255}){255}` (16 million nodes unrolled) and `(a{255}){255}` are refused; a single
`[0-9]{255}` is fine. -/
theorem vector_regex_size :
    (compileRegex false b!"((a{255}){255}){255}").toOption.isNone = true ∧
    (compileRegex false b!"(a{255}){255}").toOption.isNone = true ∧
    (compileRegex false b!"[0-9]{255}").toOption.isSome = true := by
  decide +kernel

end LeanNginx.Spec
