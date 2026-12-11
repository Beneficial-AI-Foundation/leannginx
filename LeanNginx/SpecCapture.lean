import LeanNginx.SpecConfigText
import LeanNginx.Proofs.RegexCapParse
import LeanNginx.Proofs.RegexCapBound
/-!
# Regex captures (`$1` … `$9`): nginx's `ngx_http_regex_exec` over PCRE2

nginx runs a regex location's pattern with PCRE2 and keeps the captures of the first match
(leftmost start, then PCRE's backtracking order) for `$1` … `$9` in `return`, `try_files` and
`proxy_pass`. leannginx compiles the same pattern a second time, with its groups and the priority
of every choice (`compileCap`: alternation left first, greedy `*`/`+`/`?`/`{n,m}` take more first,
lazy `*?`/`+?`/`??`/`{n,m}?` fewer first), and runs it on a thread machine without backtracking
(`capMatch`, a Pike-style VM: at most one thread per thread key, `capState_length`).

* (a) it matches exactly when the location's regex matches (`capMatch_isSome_iff`: against
  `compileRegex`, whose meaning is R6);
* (b) its captures are PCRE's: `capMatch P w = pcreFirst P w` (`capMatch_eq_pcreFirst`), where
  `pcreFirst` is written from PCRE's documented search, not from the machine: start positions left
  to right, top-level alternatives in order, and for each the list of all ways the pattern can
  match in backtracking order (`TRe.parses`: alternation left first, greedy loops take one more
  iteration first, an iteration that matched the empty string ends the loop, as in PCRE2);
* (c) a capture is a piece of the routed path (`locCaps_infix`) and enters the answer only through
  `Vars.lookup`, i.e. through `expand` in `return`/`try_files` and the `proxy_pass` template;
  R7, R17, R33 and R53 quantify over all variable values, so they cover every capture.

Corresponds to nginx-tests `rewrite.t`/`regex.t` (captures part), `proxy_variables.t`.
-/

namespace LeanNginx.Spec
open LeanNginx LeanNginx.Proofs

/-! ## (a) the capture machine matches when the location's regex does -/

/-- `capCi` recovers a case mode that compiles the location's pattern to the same regex. -/
theorem capCi_ok (ci : Bool) (p : Bytes) (re : Re) (h : compileRegex ci p = .ok re) :
    compileRegex (capCi p re) p = .ok re := by
  unfold capCi
  cases h0 : compileRegex false p with
  | error e =>
    cases ci
    · rw [h] at h0; cases h0
    · exact h
  | ok r =>
    by_cases hr : r = re
    · subst hr; simpa using h0
    · cases ci
      · rw [h] at h0; cases h0; exact absurd rfl hr
      · show compileRegex (!(r == re)) p = _
        rw [show (r == re) = false from beq_eq_false_iff_ne.mpr hr]; exact h

/-- **The capture machine of a regex location matches exactly the URIs its regex matches**: for
a regex location written `~ p` or `~* p` (`compileRegex ci p = .ok re`), whenever its capture
program compiles, `capMatch` finds a match iff `regexMatches re`. -/
theorem capProgOf_matches (l : Location) (ci : Bool) (re : Re) (P : CapProg)
    (hk : l.kind = .regex re) (hr : compileRegex ci l.uri = .ok re) (hP : capProgOf l = some P)
    (w : Bytes) : (capMatch P w).isSome = regexMatches re w := by
  have hc0 : capCompile l = some (.ok P) := by
    unfold capProgOf at hP
    split at hP <;> simp_all
  have hc : compileCap (capCi l.uri re) l.uri = .ok P := by
    unfold capCompile at hc0
    rw [hk] at hc0
    simpa using hc0
  exact capMatch_isSome_iff _ _ re P (capCi_ok ci _ re hr) hc w

/-- **`nginx -t` accepts captures only where they work**: in a location it accepts, if `return`,
`try_files` or `proxy_pass` uses `$1` … `$9`, the location's capture program compiled (so the
server never meets a capture it cannot compute), and a `proxy_pass` capture template sits in a
regex location. -/
theorem elabLocation_caps (d : Directive) (l : Location) (h : elabLocation d = .ok l)
    (hu : locUsesCaps l = true) : ∀ e, capCompile l ≠ some (.error e) := by
  intro e he
  unfold elabLocation at h
  rw [ebind_ok] at h
  obtain ⟨⟨kind, uri⟩, _, h⟩ := h
  simp only at h
  split at h
  · split at h
    · rw [ebind_ok] at h
      obtain ⟨l1, _, h⟩ := h
      split at h <;> (try split at h) <;> (try split at h) <;> (try split at h) <;>
        simp_all [ethrow_ok, ebind_ok, epure_ok, emap_ok]
    · simp [ethrow_ok, ebind_ok, emap_ok] at h
  · simp [ethrow_ok, ebind_ok, emap_ok] at h

/-- **Every accepted regex location that uses captures has a capture program, and it matches
exactly when the location does.** -/
theorem elabLocation_capProg (d : Directive) (l : Location) (h : elabLocation d = .ok l)
    (hu : locUsesCaps l = true) (re : Re) (hk : l.kind = .regex re) :
    ∃ P, capProgOf l = some P ∧ ∀ w, (capMatch P w).isSome = regexMatches re w := by
  obtain ⟨_, _, ht, _⟩ := elabLocation_text d l h
  have hci : ∃ ci, compileRegex ci l.uri = .ok re := by
    rcases ht with ⟨u, _, _, hk', _⟩ | ⟨u, _, hk', _⟩ | ⟨u, _, hk', _⟩ |
        ⟨u, re', _, hc, hk', hu'⟩ | ⟨u, re', _, hc, hk', hu'⟩
    · rw [hk] at hk'; cases hk'
    · rw [hk] at hk'; cases hk'
    · rw [hk] at hk'; cases hk'
    · rw [hk] at hk'; cases hk'; exact ⟨false, hu' ▸ hc⟩
    · rw [hk] at hk'; cases hk'; exact ⟨true, hu' ▸ hc⟩
  obtain ⟨ci, hci⟩ := hci
  have hne := elabLocation_caps d l h hu
  cases hP : capProgOf l with
  | some P => exact ⟨P, rfl, capProgOf_matches l ci re P hk hci hP⟩
  | none =>
    exfalso
    unfold capProgOf at hP
    unfold capCompile at hP hne
    rw [hk] at hP hne
    simp only at hP hne
    cases hc : compileCap (capCi l.uri re) l.uri with
    | ok P => rw [hc] at hP; cases hP
    | error e => exact hne e (by rw [hc])

/-! ## (b) the captures are PCRE's first match -/

/-- **The capture machine returns PCRE's first match** (`pcreFirst`: leftmost start, then the
top-level alternatives in order, then backtracking order). -/
theorem capMatch_pcre (P : CapProg) (w : Bytes) : capMatch P w = pcreFirst P w :=
  capMatch_eq_pcreFirst P w

/-- **The captures a location's `$1` … `$9` see** are those of PCRE's first match of the
location's pattern on the routed path; an unset group, or no match, gives the empty string. -/
theorem locCaps_pcre (l : Location) (uri : Bytes) :
    locCaps l uri = (if locUsesCaps l then
      match capProgOf l with
      | some P => match pcreFirst P uri with
        | some c => capTexts uri c
        | none => []
      | none => []
    else []) := by
  unfold locCaps
  by_cases hu : locUsesCaps l = true
  · simp only [hu, if_true]
    cases capProgOf l with
    | some P => simp only [capMatch_eq_pcreFirst]; cases pcreFirst P uri <;> rfl
    | none => rfl
  · simp [hu]

/-! ## (c) captures are pieces of the path, read only through `Vars.lookup` -/

/-- **A capture is a piece of the routed path.** -/
theorem locCaps_infix (l : Location) (uri : Bytes) : ∀ x ∈ locCaps l uri, x <:+: uri := by
  intro x hx
  have hc : ∀ c, ∀ x ∈ capTexts uri c, x <:+: uri := by
    intro c x hx
    simp only [capTexts, List.mem_map] at hx
    obtain ⟨o, _, rfl⟩ := hx
    split
    · exact ((List.take_prefix _ _).isInfix).trans (List.drop_suffix _ _).isInfix
    · exact List.nil_infix
  unfold locCaps at hx
  split at hx
  · split at hx
    · split at hx
      · exact hc _ x hx
      · simp at hx
    · simp at hx
  · simp at hx

/-- **`$1` … `$9` read the hop's captures** (`$1` is the first group; a group the match left
unset, or one the pattern does not have, is empty, as in nginx). -/
theorem lookup_cap (v : Vars) (d : UInt8) (hd : isCapName [d] = true) :
    v.lookup [d] = some (v.caps.getD (d.toNat - 48) []) := by
  have h1 : (49 : UInt8) ≤ d ∧ d ≤ 57 := by simpa [isCapName] using hd
  have hne : ∀ (a b : UInt8) (l : List UInt8), ([d] == a :: b :: l) = false := by
    intro a b l; simp
  unfold Vars.lookup
  simp only [hne, Bool.or_false, Bool.false_eq_true, if_false, hd, if_true, List.headD_cons]

/-- `$0` and `${1}` are not captures (nginx: `$0` is not a capture variable, `${1}` names the
variable `1`): `nginx -t` refuses them; `$12` is `$1` followed by `2`, as in nginx. -/
theorem vector_cap_names :
    (argsError (.mk b!"return" [b!"200", b!"$0"] none)).isSome = true ∧
    (argsError (.mk b!"return" [b!"200", b!"${1}"] none)).isSome = true ∧
    argsError (.mk b!"return" [b!"200", b!"$1$9 $12"] none) = none ∧
    argsError (.mk b!"try_files" [b!"/$1", b!"=404"] none) = none ∧
    (argsError (.mk b!"proxy_set_header" [b!"X", b!"$1"] none)) = none ∧
    (argsError (.mk b!"proxy_pass" [b!"http://h/$host"] none)).isSome = true ∧
    argsError (.mk b!"proxy_pass" [b!"http://h/x/$1"] none) = none ∧
    expand { (default : Vars) with caps := [b!"/a", b!"b", b!"c"] } b!"[$1][$2][$3][$12]" =
      b!"[b][c][][b2]" := by
  decide +kernel

/-- **`nginx -t` refuses captures where they cannot work**: in `proxy_pass` outside a regex
location, in its host, a URI part without captures in a regex location (nginx's rule), and in
`proxy_set_header`. -/
theorem vector_cap_refused :
    (upCaps false b!"http://h/x/$1" { host := "h", port := 80, uri := some b!"/x/$1" }).toOption
      = none ∧
    (upCaps true b!"http://h$1/x/$1" { host := "h$1", port := 80, uri := some b!"/x/$1" }).toOption
      = none ∧
    (upCaps true b!"http://h/x/" { host := "h", port := 80, uri := some b!"/x/" }).toOption = none ∧
    upCaps true b!"http://h/x/$1" { host := "h", port := 80, uri := some b!"/x/$1" } =
      .ok { host := "h", port := 80, uri := some b!"/x/", capTail := some b!"$1" } ∧
    proxyVarKnown b!"1" = false := by
  decide +kernel

/-! ## Vectors: PCRE's captures (checked against nginx 1.30.9 with PCRE2 10.44) -/

/-- The captures of `pat` on `w` as texts (`none` when it does not compile or match). -/
def capsOf (ci : Bool) (pat w : Bytes) : Option (List Bytes) :=
  match compileCap ci pat with
  | .ok P => (capMatch P w).map (capTexts w)
  | .error _ => none

/-- **Captures as nginx gives them**: alternation takes the first alternative that lets the rest
match; a repeated group keeps its last iteration; a group that did not take part is empty; lazy
quantifiers take as little as the rest allows, greedy ones as much; an unanchored pattern takes
the leftmost start. (The diff harness checks the same cases against nginx.) -/
theorem vector_caps :
    capsOf false b!"^/ca/(a|ab)(c|bcd)(.*)$" b!"/ca/abcd" =
      some [b!"/ca/abcd", b!"a", b!"bcd", b!""] ∧
    capsOf false b!"^/cn/((a+)(b+))c$" b!"/cn/aabbbc" =
      some [b!"/cn/aabbbc", b!"aabbb", b!"aa", b!"bbb"] ∧
    capsOf false b!"^/co/(x)?(y)$" b!"/co/y" = some [b!"/co/y", b!"", b!"y"] ∧
    capsOf false b!"^/co2/(a|(b))+$" b!"/co2/abab" = some [b!"/co2/abab", b!"b", b!"b"] ∧
    capsOf false b!"^/cl/(.*?)([0-9]*)$" b!"/cl/ab12" = some [b!"/cl/ab12", b!"ab", b!"12"] ∧
    capsOf false b!"^/cg/(.*)([0-9]*)$" b!"/cg/ab12" = some [b!"/cg/ab12", b!"ab12", b!""] ∧
    capsOf true b!"^/ci/(a+)$" b!"/CI/aAa" = some [b!"/CI/aAa", b!"aAa"] ∧
    capsOf false b!"/cu/.*?(z+)" b!"/x/cu/azzbz" = some [b!"/cu/azz", b!"zz"] ∧
    capsOf false b!"^/x/(a)" b!"/y/a" = none := by
  decide +kernel

end LeanNginx.Spec
