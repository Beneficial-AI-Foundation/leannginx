import LeanNginxSpec.Vocabulary
/-!
# Secondary specs: Regex

The requirements these primary specs are made of, each stated in full as a `def … : Prop`
with its requirement text (sentence, details, source). The statements are those of
`SRC/LEAN/PROOFS/LeanNginx/Requirements.lean`; the proof of each spec, under the same name in
`SRC/LEAN/PROOFS/LeanNginxProofs/SECONDARY_SPECS/Regex.lean`, is that theorem, so Lean checks
on every build that the two statements are the same.
-/

set_option linter.unusedVariables false

namespace LeanNginxSpec
open LeanNginx LeanNginx.Proofs
open LeanNginx.Spec (securityNames)
open LeanNginx.Spec (rfcFileAnswer rfcStep3 rfcStep4 rfcStep5)
open LeanNginx.Spec (nginxSelect)
open LeanNginx.Model (Sat World Snap mops clientLink mAccept mLink run Chan Ev Rx)
open LeanNginx.Spec (ConnTrace PlainOnTls Clean txData ProxyTrace ProxyOnTrace reqBytes)
open LeanNginx.Spec (Exchange continueEv rxData tlsPlan closeNotify)
open LeanNginx.Spec (argOf LocHeadText hackmeConf serverView ImfFixdate)
open LeanNginx.Spec (Unsupported)
open LeanNginx.Spec (FieldLineRfc TokenRfc FieldValueRfc TCharRfc FieldVCharRfc)
open LeanNginx.Spec (LimLog FreeLog pauseLog limTransRun)
open LeanNginx.Spec (WRec wireOf appData IsKU linkProg)

/--SECONDARY SPEC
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
* every compiled regex has at most `maxReSize` (10,000) nodes;
* no regex makes the matcher's work grow with the input: for every regex the matcher's state
  after any prefix of the URI is one of an explicit finite list computed from the regex alone
  (`r.derivStates`, Brzozowski's theorem for the normal form `mkAlt` builds), so it has at most
  `r.stateBound` nodes and each step builds at most `2 · stateBound²`. The bound depends only on
  the pattern; it can be exponential in the pattern's size (a constant per pattern, not a small
  one).
Source: Brzozowski derivatives; PCRE2 `pcre2pattern`; nginx `location ~`, `~*`.
-/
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
    (∀ ci p r, compileRegex ci p = .ok r → r.size ≤ maxReSize) ∧
    (∀ (re : Re) (uri : Bytes), regexMatches re uri = (re.derivs uri).nullable) ∧
    (∀ (re : Re) (w : Bytes), re.derivs w ∈ re.derivStates ∧ (re.derivs w).size ≤ re.stateBound ∧
      ∀ x, ((re.derivs w).deriv x).size ≤ 2 * re.stateBound * re.stateBound)

/--SECONDARY SPEC
**R68. `$1` … `$9` are PCRE's captures, computed without backtracking.** In a regex location
(`location ~ p` / `~* p`), `return`, `try_files` and `proxy_pass` may use the captures `$1` …
`$9` of the location's pattern on the routed path, as in nginx. They are computed by a thread
machine (`capMatch`) that reads the path once, byte by byte, and never backtracks:
* it finds a match exactly when the location's regex matches (R6's `regexMatches`), whenever its
  capture program compiles, which `nginx -t` guarantees for every accepted location that uses
  captures;
* its captures are PCRE's: those of the first match in PCRE's search order (`pcreFirst`, written
  from PCRE's documentation: leftmost start, then backtracking order), so alternation prefers the
  left alternative, greedy quantifiers the longest and lazy ones the shortest extent that lets the
  rest match, a repeated group keeps its last iteration, and a group that took no part is empty;
* it holds at most `(leafConts P.prog []).length + 1` threads after any prefix of the input: the
  work per byte is bounded by a constant of the pattern, as for R6;
* a capture is a contiguous piece of the routed path, and `$n` reads it from the hop's variables,
  so the guarantees that hold for every value of the variables apply to captures: confinement of
  `try_files` (R7), the upstream target (R17, R53: a capture template `proxy_pass http://h/u$1`
  gives `percentEncode u` followed by the percent-encoded expansion, checked like the routed
  path), and redirect targets (R33); a capture cannot add CR or LF to a head.
Source: PCRE2 `pcre2pattern` (backtracking order, "Repeated subpatterns"), `pcre2api`
(unset groups); nginx `ngx_http_regex_exec`, `location`, `return`, `try_files`, `proxy_pass`;
CWE-1333 (no exponential backtracking).
-/
def R68_regex_captures : Prop :=
    (∀ ci p re P, compileRegex ci p = .ok re → compileCap ci p = .ok P →
      ∀ w, (capMatch P w).isSome = regexMatches re w) ∧
    (∀ d l, elabLocation d = .ok l → locUsesCaps l = true → ∀ re, l.kind = .regex re →
      ∃ P, capProgOf l = some P ∧ ∀ w, (capMatch P w).isSome = regexMatches re w) ∧
    (∀ P w, capMatch P w = pcreFirst P w) ∧
    (∀ P u, (capState P u).length ≤ (leafConts P.prog []).length + 1 ∧
      ∀ v, capMatch P (u ++ v) = vmRun (capState P u) u.length v) ∧
    (∀ l uri, locCaps l uri = (if locUsesCaps l then
        match capProgOf l with
        | some P => match pcreFirst P uri with
          | some c => capTexts uri c
          | none => []
        | none => []
      else []) ∧ ∀ x ∈ locCaps l uri, x <:+: uri) ∧
    (∀ (v : Vars) d, isCapName [d] = true → v.lookup [d] = some (v.caps.getD (d.toNat - 48) []))

end LeanNginxSpec
