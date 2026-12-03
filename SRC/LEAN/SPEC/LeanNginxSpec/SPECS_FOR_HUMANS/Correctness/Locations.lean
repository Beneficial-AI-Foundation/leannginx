import SPEC.LeanNginxSpec.Vocabulary

/-!
# Correctness: Locations

Locations: the `location` block that handles a request is the one nginx would choose, and its
regular expressions mean what they say.
-/

set_option linter.unusedVariables false

namespace LeanNginxSpec
open LeanNginx LeanNginx.Proofs

/--PRIMARY SPEC
For each request path, the server picks a configured location block that matches the path, in
nginx's order: a chosen prefix location is the longest matching prefix; a chosen regular-expression
location is the first matching one in the file; and a plain prefix location is chosen only when no
regular expression matches. Conversely, when no exact location equals the path and the longest
matching prefix is marked '^~', that prefix location is chosen whatever regular expressions match.

**R4. The location is chosen in nginx's order.** The chosen location is a configured one and
matches the URI. If it is a prefix location, no matching prefix is longer. If it is a regex
location, it is the first regex location (in configuration order) that matches. If a plain prefix
location was chosen, no regex location matches. Conversely, when no exact location equals the URI
and the longest matching prefix is a `^~` location, that one is chosen, whatever regexes match.
Which location is chosen decides which `auth_basic` and which directory apply, so this order is a
security property.
Source: nginx documentation, `location`. primary-spec -/
def R4_location_order : Prop :=
  ∀ (locs : List Location) (uri : Bytes),
    (∀ l, selectLocation locs uri = some l →
      l ∈ locs ∧ matchesLoc l uri = true ∧
      (isPrefixLoc l = true → ∀ l' ∈ locs, isPrefixLoc l' = true → isPrefixB l'.uri uri = true →
        l'.uri.length ≤ l.uri.length) ∧
      (∀ re, l.kind = .regex re → locs.find? (regexHit uri) = some l) ∧
      (l.kind = .pre → locs.find? (regexHit uri) = none)) ∧
    (∀ p ∈ locs, p.kind = .noRegex → isPrefixB p.uri uri = true →
      (∀ l ∈ locs, ¬ (l.kind = .exact ∧ l.uri = uri)) →
      (∀ l ∈ locs, isPrefixLoc l = true → isPrefixB l.uri uri = true →
        l = p ∨ l.uri.length < p.uri.length) →
      selectLocation locs uri = some p)

/--PRIMARY SPEC
If an exact location ('location = /path') equals the requested path, an exact location for that
path is chosen, whatever else is configured.

**R5. An exact location always wins.** If a `location = /uri` equals the URI, an exact
location for that URI is chosen, whatever else is configured.
Source: nginx documentation, `location`. -/
def R5_exact_location_wins : Prop :=
  ∀ (locs : List Location) (uri : Bytes) (he : ∃ l ∈ locs, l.kind = .exact ∧ l.uri = uri),
    ∃ l, selectLocation locs uri = some l ∧ l.kind = .exact ∧ l.uri = uri

/--PRIMARY SPEC
The server's regular-expression matcher answers yes exactly for the paths in the expression's
mathematical meaning. The translation from nginx's pattern syntax is exact for alternatives ('|'),
the anchors '^' and '$' (where '$' also allows one final newline, as in nginx), patterns without
special characters (they match every path that contains them), case-insensitive matching ('~*'),
and the classes \d, \w, \s and [:name:] (their ASCII meaning; unknown class names are refused).
Every compiled expression has at most 10,000 parts.

**R6. Location regexes mean what they say.** The matcher is exact: for every compiled regex
and every URI it answers yes exactly when the URI is in the regex's language (the textbook
inductive semantics `Matches`). The translation from nginx's PCRE syntax is exact on what decides
most access rules:
* a pattern matches exactly what one of its top-level `|` alternatives matches;
* an alternative matches `pre ++ mid ++ post` where its body matches `mid`; `^` forces `pre` to be
  empty, `$` forces `post` to be empty *or a single newline* (PCRE's `$`, which nginx uses: so
  `GET /admin%0A` is guarded by `location ~ ^/admin$`, as in nginx);
* a pattern without metacharacters matches exactly the URIs containing it;
* `~*` ignores ASCII case for every pattern;
* `\d`, `\w`, `\s` and POSIX classes `[:name:]` are their ASCII sets, and unknown POSIX names are
  refused;
* every compiled regex has at most `maxReSize` (10,000) nodes (no regex blows up the matcher).
Source: Brzozowski derivatives; PCRE2 `pcre2pattern`; nginx `location ~`, `~*`. primary-spec -/
def R6_regex_exact : Prop :=
    (∀ (re : Re) (uri : Bytes), regexMatches re uri = true ↔ Matches re uri) ∧
    (∀ ci p r, compileRegex ci p = .ok r → ∀ s,
      Matches r s ↔ ∃ q ∈ splitTopAlts p, ∃ r', compileAlt ci q = .ok r' ∧ Matches r' s) ∧
    (∀ ci pat r, compileAlt ci pat = .ok r →
      ∃ core, parseAlt ci (4 * (altBody pat).length + 4) (altBody pat) = .ok (core, []) ∧
        ∀ s, Matches r s ↔ ∃ pre mid post, s = pre ++ mid ++ post ∧ Matches core mid ∧
          (startAnchored pat = true → pre = []) ∧
          (endAnchored pat = true → post = [] ∨ post = [10])) ∧
    (∀ p, (∀ c ∈ p, isRegexMeta c = false) → ∀ r, compileRegex false p = .ok r →
      ∀ s, Matches r s ↔ ∃ a b, s = a ++ p ++ b) ∧
    (∀ p r, compileRegex true p = .ok r → ∀ s, Matches r s ↔ Matches r (lowerB s)) ∧
    (∀ x : UInt8, CClass.mem ⟨false, digitR⟩ x = isDigit x ∧
      CClass.mem ⟨false, wordR⟩ x = (isDigit x || isAlpha x || x == 95) ∧
      CClass.mem ⟨false, spaceR⟩ x = (x == 32 || (9 ≤ x && x ≤ 13))) ∧
    (∀ name, (name ∈ posixNames →
        ∃ rs, posixClass name = some rs ∧ ∀ x, CClass.mem ⟨false, rs⟩ x = posixSpec name x) ∧
      (name ∉ posixNames → posixClass name = none)) ∧
    (∀ ci p r, compileRegex ci p = .ok r → r.size ≤ maxReSize)

end LeanNginxSpec
