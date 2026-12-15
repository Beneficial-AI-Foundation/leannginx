import LeanNginx.SpecRfc
import LeanNginx.SpecAccess
import LeanNginx.SpecAuthRegex
import LeanNginx.Proofs.RegexStates
import LeanNginx.Vocab.SpecRouting
/-!
# Location selection as nginx documents it, regex locations over protected prefixes, user files

1. **nginx's location algorithm** (`nginxSelect`), written from the nginx documentation of
   `location`, and the proof that `selectLocation` *is* that algorithm for every configuration
   and URI (`selectLocation_eq_nginxSelect`), not only that its choice is a valid one. The mutants
   of the 2026-12-11 review (`mutantNoPlainPrefix`, `mutantNoRegex`) both differ from it.
2. **Regex locations that take requests from a protected prefix** (nginx-tests: none; the classic
   `location /vault/ { auth_basic … }` + `location ~ \.png$ { }` bypass). `nginx -t` warns about
   every such pair (`regexShadows`, `shadowWarnings`), and without a warning a regex location that
   answers a URI under a plain prefix location refuses whatever that location refuses
   (`regexShadows_sound`, `elabConfig_no_shadow`).
3. **The user file is read line by line, in order** (`parseUsers_append`, `parseUsers_line`), so
   R16's "first entry wins" is about the file's first line for the user.
4. **The regex matcher holds one of finitely many states** (`regex_finite_states`).
-/

set_option linter.unusedSimpArgs false

namespace LeanNginx.Spec
open LeanNginx LeanNginx.Proofs

/-! ## 1. nginx's location algorithm (nginx docs, `location`)

"To find location matching a given request, nginx first checks locations defined using the prefix
strings (prefix locations). Among them, the location with the longest matching prefix is selected
and remembered. Then regular expressions are checked, in the order of their appearance in the
configuration file. The search of regular expressions terminates on the first match, and the
corresponding configuration is used. If no match with a regular expression is found then the
configuration of the prefix location remembered earlier is used. […] If the longest matching
prefix location has the `^~` modifier then regular expressions are not checked. […] Using the `=`
modifier it is possible to define an exact match of URI and location. If an exact match is found,
the search terminates." -/

theorem maxUriLen_cons (l : Location) (ls : List Location) :
    maxUriLen (l :: ls) = max l.uri.length (maxUriLen ls) := rfl

/-- The fold `longest` returns the first location of maximal path length. -/
theorem longest_eq_find : ∀ (xs : List Location) (best : Option Location),
    longest xs best = (best.toList ++ xs).find? (fun l => l.uri.length == maxUriLen (best.toList ++ xs))
  | [], none => rfl
  | [], some b => by simp [longest, maxUriLen]
  | x :: xs, none => by
    simp only [longest]
    rw [longest_eq_find xs (some x)]
    rfl
  | x :: xs, some b => by
    simp only [longest]
    have hx : x.uri.length ≤ maxUriLen (x :: xs) := Nat.le_max_left _ _
    by_cases hlt : b.uri.length < x.uri.length
    · simp only [hlt, ↓reduceIte]
      rw [longest_eq_find xs (some x)]
      simp only [Option.toList_some, List.cons_append, List.nil_append]
      have hM : maxUriLen (b :: x :: xs) = maxUriLen (x :: xs) := by
        rw [maxUriLen_cons]; omega
      have hb : (b.uri.length == maxUriLen (x :: xs)) = false := by
        simp only [beq_eq_false_iff_ne]; omega
      rw [hM]
      conv => rhs; rw [List.find?_cons, hb]
    · simp only [hlt, ↓reduceIte]
      rw [longest_eq_find xs (some b)]
      simp only [Option.toList_some, List.cons_append, List.nil_append]
      have hxb : x.uri.length ≤ b.uri.length := by omega
      have hM : maxUriLen (b :: x :: xs) = maxUriLen (b :: xs) := by
        simp only [maxUriLen_cons]; omega
      rw [hM, List.find?_cons, List.find?_cons]
      by_cases hb : (b.uri.length == maxUriLen (b :: xs)) = true
      · rw [hb]
      · have hb' : (b.uri.length == maxUriLen (b :: xs)) = false := by simpa using hb
        have hbl : b.uri.length ≤ maxUriLen (b :: xs) := Nat.le_max_left _ _
        have hne : b.uri.length ≠ maxUriLen (b :: xs) := by simpa using hb
        have hxf : (x.uri.length == maxUriLen (b :: xs)) = false := by
          simp only [beq_eq_false_iff_ne]; omega
        rw [hb']
        dsimp only
        rw [List.find?_cons, hxf]

theorem rememberedPrefix_eq (locs : List Location) (uri : Bytes) :
    longest (locs.filter fun l => isPrefixLoc l && isPrefixB l.uri uri) none =
      rememberedPrefix locs uri := by
  rw [longest_eq_find]
  have : (fun l : Location => isPrefixLoc l && isPrefixB l.uri uri) =
      (fun l => (l.kind == .pre || l.kind == .noRegex) && isPrefixB l.uri uri) := by
    funext l; cases hk : l.kind <;> simp [isPrefixLoc, hk]
  unfold rememberedPrefix prefixMatches
  rw [this]
  rfl

theorem firstRegex_eq (locs : List Location) (uri : Bytes) :
    locs.find? (regexHit uri) = firstRegex locs uri := by
  unfold firstRegex
  congr 1

/-- **`selectLocation` is nginx's documented algorithm**, for every list of locations and every
URI: equality, not only "the choice is a valid one". -/
theorem selectLocation_eq_nginxSelect (locs : List Location) (uri : Bytes) :
    selectLocation locs uri = nginxSelect locs uri := by
  unfold selectLocation nginxSelect
  rw [rememberedPrefix_eq, firstRegex_eq]
  cases locs.find? (fun l => l.kind == .exact && l.uri == uri) with
  | some e => rfl
  | none =>
    simp only
    cases rememberedPrefix locs uri with
    | none => rfl
    | some p =>
      simp only
      split
      · rfl
      · cases firstRegex locs uri <;> rfl

/-- Some location is chosen whenever one matches. -/
theorem selectLocation_total (locs : List Location) (uri : Bytes) (l : Location)
    (hl : l ∈ locs) (hm : matchesLoc l uri = true) : ∃ l', selectLocation locs uri = some l' := by
  rw [selectLocation_eq_nginxSelect]
  unfold nginxSelect
  split
  · exact ⟨_, rfl⟩
  · rename_i hx
    split
    · split
      · exact ⟨_, rfl⟩
      · split <;> exact ⟨_, rfl⟩
    · rename_i hp
      unfold matchesLoc at hm
      split at hm
      · rename_i hk
        rw [List.find?_eq_none] at hx
        exact absurd (by simp [hk, beq_iff_eq.mp hm]) (hx l hl)
      · rename_i re hk
        have : (firstRegex locs uri).isSome := by
          unfold firstRegex
          rw [List.find?_isSome]; exact ⟨l, hl, by simp [hk, hm]⟩
        exact Option.isSome_iff_exists.mp this
      · rename_i hk1 hk2
        have hpm : l ∈ prefixMatches locs uri := by
          unfold prefixMatches
          rw [List.mem_filter]
          refine ⟨hl, ?_⟩
          cases hk : l.kind <;> simp_all
        have : (rememberedPrefix locs uri).isSome := by
          unfold rememberedPrefix
          rw [List.find?_isSome]
          -- some matching prefix has the maximal length
          have hex : ∀ (ps : List Location), ps ≠ [] →
              ∃ q ∈ ps, (q.uri.length == maxUriLen ps) = true := by
            intro ps hps
            induction ps with
            | nil => exact absurd rfl hps
            | cons q qs ih =>
              by_cases hq : maxUriLen qs ≤ q.uri.length
              · exact ⟨q, List.mem_cons_self, by
                  simp only [beq_iff_eq, maxUriLen_cons]; exact (Nat.max_eq_left hq).symm⟩
              · cases qs with
                | nil => simp [maxUriLen] at hq
                | cons q' qs' =>
                  obtain ⟨r, hr, hr'⟩ := ih (by simp)
                  refine ⟨r, List.mem_cons_of_mem _ hr, ?_⟩
                  simp only [beq_iff_eq] at hr' ⊢
                  rw [maxUriLen_cons]; omega
          exact hex _ (List.ne_nil_of_mem hpm)
        rw [hp] at this
        simp at this

/-- nginx-tests `location.t` style vectors: a plain prefix is chosen when nothing else matches (the
review's mutant `mutantNoPlainPrefix` chose nothing), a regex beats a plain prefix, `^~` beats a
regex, `=` beats everything. -/
def vAdmin : Location := { kind := .pre, uri := b!"/admin/", s := { authBasic := some (some b!"admin") } }
def vAny : Location := { kind := .regex (.star anyByte), uri := b!".*" }
def vNoRe : Location := { kind := .noRegex, uri := b!"/admin/" }
def vExact : Location := { kind := .exact, uri := b!"/admin/x" }

theorem vector_nginxSelect :
    nginxSelect [vAdmin] b!"/admin/x" = some vAdmin ∧
    nginxSelect [vAdmin, vAny] b!"/admin/x" = some vAny ∧
    nginxSelect [vNoRe, vAny] b!"/admin/x" = some vNoRe ∧
    nginxSelect [vAny, vNoRe, vExact] b!"/admin/x" = some vExact ∧
    nginxSelect [vAdmin] b!"/other" = none := by
  decide +kernel

/-! ### The review's mutants of `selectLocation` (probes `P2_mutants`, `P2_selectMutant`)

Both satisfied R4's statement before this file; both differ from `nginxSelect`, so neither can
replace `selectLocation` in R4 now. -/

/-- Never picks a plain prefix location (its `auth_basic` would vanish). -/
def mutantNoPlainPrefix (locs : List Location) (uri : Bytes) : Option Location :=
  match locs.find? (fun l => l.kind == .exact && l.uri == uri) with
  | some l => some l
  | none =>
    match longest (locs.filter fun l => isPrefixLoc l && isPrefixB l.uri uri) none with
    | some p => if p.kind == .noRegex then some p else locs.find? (regexHit uri)
    | none => locs.find? (regexHit uri)

/-- Never picks a regex location. -/
def mutantNoRegex (locs : List Location) (uri : Bytes) : Option Location :=
  match selectLocation locs uri with
  | some l => match l.kind with | .regex _ => none | _ => some l
  | none => none

theorem mutants_refuted :
    mutantNoPlainPrefix [vAdmin] b!"/admin/x" ≠ nginxSelect [vAdmin] b!"/admin/x" ∧
    mutantNoRegex [vAdmin, vAny] b!"/admin/x" ≠ nginxSelect [vAdmin, vAny] b!"/admin/x" := by
  decide +kernel

/-! ## 2. A regex location over a protected prefix (`nginx -t` warning) -/

theorem authDenied_eq (s : Settings) (users : Bytes → List (Bytes × Bytes)) (authz : Option Bytes) :
    authDenied s users authz = (s.authOn && !basicOk (users (s.authUserFile.getD [])) authz) := by
  unfold authDenied Settings.authOn
  cases s.authBasic with
  | none => rfl
  | some o => cases o <;> rfl

theorem accessAllowed_of_all_allow (rules : List AccessRule) (c : ClientAddr)
    (h : rules.all (·.allow) = true) : accessAllowed rules c = true := by
  unfold accessAllowed
  cases hf : firstMatch (accessView rules c) rules with
  | none => rfl
  | some r =>
    obtain ⟨pre, post, he, _, _⟩ := (firstMatch_spec _ _ _).mp hf
    rw [List.all_eq_true] at h
    exact h r (by rw [he]; simp)

theorem mergedSettings_eq (h : HttpConf) (sv : Server) (l : Location) :
    mergedSettings h sv l = effective h sv l := rfl

/-- **Soundness of the `-t` check.** If `nginx -t` reports no regex location over a protected prefix
for server `sv` (`regexShadows h sv = []`), then for every URI under a plain prefix location `p`
of `sv`, the location chosen exists and either is not a regex location, and then its path is
`p`'s or a longer one below it (a location written for that path), or it is a regex location and
refuses whatever `p` refuses: every request `p`'s `auth_basic` would refuse (401) and every client
`p`'s `allow`/`deny` would refuse (403); and when `p` refuses anyone, it has no `return` (which
would answer before those checks). -/
theorem regexShadows_sound (h : HttpConf) (sv : Server) (hno : regexShadows h sv = [])
    (p : Location) (hp : p ∈ sv.locations) (hk : p.kind = .pre) (uri : Bytes)
    (hu : isPrefixB p.uri uri = true) :
    ∃ l, selectLocation sv.locations uri = some l ∧ l ∈ sv.locations ∧
      ((∀ re, l.kind ≠ .regex re) → isPrefixB p.uri l.uri = true) ∧
      (∀ re, l.kind = .regex re →
        (∀ users authz, authDenied (effective h sv p) users authz = true →
          authDenied (effective h sv l) users authz = true) ∧
        (∀ c, accessDenied (effective h sv p) c = true → accessDenied (effective h sv l) c = true) ∧
        ((∃ users authz, authDenied (effective h sv p) users authz = true) ∨
          (∃ c, accessDenied (effective h sv p) c = true) → l.ret = none)) := by
  have hpm : matchesLoc p uri = true := by simp [matchesLoc, hk, hu]
  obtain ⟨l, hs⟩ := selectLocation_total sv.locations uri p hp hpm
  obtain ⟨hl, hm⟩ := selectLocation_sound sv.locations uri l hs
  refine ⟨l, hs, hl, ?_, ?_⟩
  · intro hnr
    cases hlk : l.kind with
    | exact =>
      simp [matchesLoc, hlk] at hm
      rw [hm]; exact hu
    | regex re => exact absurd hlk (hnr re)
    | pre | noRegex =>
      have hlen := selectLocation_longest sv.locations uri l hs (by simp [isPrefixLoc, hlk]) p hp
        (by simp [isPrefixLoc, hk]) hu
      have hlu : isPrefixB l.uri uri = true := by simpa [matchesLoc, hlk] using hm
      unfold isPrefixB at *
      rw [List.isPrefixOf_iff_prefix] at *
      exact List.prefix_of_prefix_length_le hu hlu hlen
  · intro re hre
    have hf := selectLocation_regex sv.locations uri l re hs hre
    have hhit := List.find?_some hf
    simp only [regexHit, hre] at hhit
    have ⟨w, hw⟩ : ∃ w, uri = p.uri ++ w := by
      unfold isPrefixB at hu
      obtain ⟨w, hw⟩ := List.isPrefixOf_iff_prefix.mp hu
      exact ⟨w, hw.symm⟩
    rw [hw] at hhit
    have hmay := maybeNonEmpty_derivs_of_match re p.uri w hhit
    have hmem_of : (!guardCovers (mergedSettings h sv l) (mergedSettings h sv p) ||
        (l.ret.isSome && (mergedSettings h sv p).guards)) = true → False := by
      intro hc
      have hmem : (p, l) ∈ regexShadows h sv := by
        unfold regexShadows
        rw [List.mem_flatMap]
        refine ⟨p, hp, ?_⟩
        simp only [hk, beq_self_eq_true, ↓reduceIte]
        rw [List.mem_filterMap]
        refine ⟨l, hl, ?_⟩
        simp only [hre]
        rw [if_pos (by simp only [regexMayMatchUnder, hmay, Bool.true_and]; exact hc)]
      rw [hno] at hmem
      simp at hmem
    have hcov : guardCovers (mergedSettings h sv l) (mergedSettings h sv p) = true := by
      cases hc : guardCovers (mergedSettings h sv l) (mergedSettings h sv p) with
      | true => rfl
      | false => exact (hmem_of (by simp [hc])).elim
    have hret : ((∃ users authz, authDenied (effective h sv p) users authz = true) ∨
        (∃ c, accessDenied (effective h sv p) c = true)) → l.ret = none := by
      intro hex
      cases hr : l.ret with
      | none => rfl
      | some x =>
        exfalso
        have hg : (mergedSettings h sv p).guards = true := by
          rw [mergedSettings_eq]
          rcases hex with ⟨users, authz, hd⟩ | ⟨c, hd⟩
          · rw [authDenied_eq] at hd
            simp only [Bool.and_eq_true] at hd
            simp [Settings.guards, hd.1]
          · unfold Settings.guards
            cases hall : ((effective h sv p).access.getD []).all (·.allow) with
            | false => simp
            | true =>
              unfold accessDenied at hd
              rw [accessAllowed_of_all_allow _ c hall] at hd
              cases hd
        exact hmem_of (by simp [hr, hg])
    rw [mergedSettings_eq, mergedSettings_eq] at hcov
    simp only [guardCovers, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_true_eq] at hcov
    obtain ⟨hauth, hacc⟩ := hcov
    refine ⟨?_, ?_, hret⟩
    · intro users authz hd
      rw [authDenied_eq] at hd ⊢
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hd ⊢
      rcases hauth with ha | ⟨ha, hfile⟩
      · rw [hd.1] at ha; cases ha
      · rw [hfile]; exact ⟨ha, hd.2⟩
    · intro c hd
      unfold accessDenied at hd ⊢
      rcases hacc with ha | ha
      · rw [accessAllowed_of_all_allow _ c ha] at hd; cases hd
      · rw [ha]; exact hd

/-- `nginx -t` prints every warning of `shadowWarnings` (after the directive warnings). -/
theorem elabConfig_warnings (ds : List Directive) (cfg : Config) (w : List String)
    (h : elabConfig ds = .ok (cfg, w)) :
    w = configWarnings ds ++ shadowWarnings cfg.http ++ aliasWarnings cfg.http := by
  obtain ⟨st, _, _, rfl, hw, _⟩ := elabConfig_ok ds cfg w h
  exact hw

/-- No shadow warning means no shadowing pair in any server. -/
theorem shadowWarnings_nil (h : HttpConf) (hw : shadowWarnings h = []) :
    ∀ sv ∈ h.servers, regexShadows h sv = [] := by
  intro sv hs
  unfold shadowWarnings at hw
  rw [List.flatMap_eq_nil_iff] at hw
  simpa using hw sv hs

/-- **End to end for an accepted configuration**: `nginx -t` shows every shadow warning, and
when there is none, every URI under a plain prefix location of any server is answered by a
location written for that path, or by a regex location that refuses whatever the prefix
location refuses. -/
theorem elabConfig_no_shadow (ds : List Directive) (cfg : Config) (w : List String)
    (h : elabConfig ds = .ok (cfg, w)) :
    (∀ m ∈ shadowWarnings cfg.http, m ∈ w) ∧
    (shadowWarnings cfg.http = [] → ∀ sv ∈ cfg.http.servers, ∀ p ∈ sv.locations, p.kind = .pre →
      ∀ uri, isPrefixB p.uri uri = true →
      ∃ l, selectLocation sv.locations uri = some l ∧ l ∈ sv.locations ∧
        ((∀ re, l.kind ≠ .regex re) → isPrefixB p.uri l.uri = true) ∧
        (∀ re, l.kind = .regex re →
          (∀ users authz, authDenied (effective cfg.http sv p) users authz = true →
            authDenied (effective cfg.http sv l) users authz = true) ∧
          (∀ c, accessDenied (effective cfg.http sv p) c = true →
            accessDenied (effective cfg.http sv l) c = true) ∧
          ((∃ users authz, authDenied (effective cfg.http sv p) users authz = true) ∨
            (∃ c, accessDenied (effective cfg.http sv p) c = true) → l.ret = none))) := by
  refine ⟨fun m hm => by
    rw [elabConfig_warnings ds cfg w h]; exact List.mem_append_left _ (List.mem_append_right _ hm), ?_⟩
  intro hw sv hs p hp hk uri hu
  exact regexShadows_sound cfg.http sv (shadowWarnings_nil _ hw sv hs) p hp hk uri hu

/-- The shadowing pairs (by path) `nginx -t` reports for the first server of a configuration text. -/
def shadowsOf (t : Bytes) : Option (List (Bytes × Bytes)) :=
  (cfgOf t).bind fun c => c.http.servers.head?.map fun sv =>
    (regexShadows c.http sv).map fun (p, r) => (p.uri, r.uri)

/-- Vectors (the review's probe `P1_footgun`): the bypass configuration is reported; `^~`, a regex
location with the same protection, and a regex that cannot match under the prefix are not; the
regex locations of a configuration like hackme.click's are not reported either. -/
theorem vector_regex_shadow_bypass :
    shadowsOf b!"http { server { location /vault/ { auth_basic \"v\"; auth_basic_user_file f; } location ~ \\.png$ { } } }" =
      some [(b!"/vault/", b!"\\.png$")] := by
  decide +kernel

theorem vector_regex_shadow_noRegex :
    shadowsOf b!"http { server { location ^~ /vault/ { auth_basic \"v\"; auth_basic_user_file f; } location ~ \\.png$ { } } }" =
      some [] := by
  decide +kernel

theorem vector_regex_shadow_same_auth :
    shadowsOf b!"http { server { location /vault/ { auth_basic \"v\"; auth_basic_user_file f; } location ~ \\.png$ { auth_basic \"w\"; auth_basic_user_file f; } } }" =
      some [] := by
  decide +kernel

theorem vector_regex_shadow_disjoint :
    shadowsOf b!"http { server { location /vault/ { auth_basic \"v\"; auth_basic_user_file f; } location ~ ^/api/ { } } }" =
      some [] := by
  decide +kernel

theorem vector_regex_shadow_deny :
    shadowsOf b!"http { server { location /vault/ { deny all; } location ~* \\.(png|ico)$ { } } }" =
      some [(b!"/vault/", b!"\\.(png|ico)$")] := by
  decide +kernel

/-- A regex location with the prefix location's own password but a `return` is reported: the
`return` answers before the password is checked (the re-review's case). Under a prefix location
that refuses nobody, a `return` in a regex location is not reported. -/
theorem vector_regex_shadow_return :
    shadowsOf b!"http { server { location /vault/ { auth_basic \"v\"; auth_basic_user_file f; } location ~ \\.png$ { auth_basic \"v\"; auth_basic_user_file f; return 200 \"hello\"; } } }" =
      some [(b!"/vault/", b!"\\.png$")] ∧
    shadowsOf b!"http { server { location /pub/ { } location ~ \\.png$ { return 200 \"hello\"; } } }" =
      some [] := by
  decide +kernel

theorem vector_regex_shadow_hackme :
    shadowsOf b!"http { server { location = / { try_files /q/$args.html /index.html; } location ^~ /vault/ { auth_basic \"vault\"; auth_basic_user_file h; } location ^~ /staff/ { auth_basic \"staff\"; auth_basic_user_file s; try_files $uri $uri.html =404; } location /files/ { autoindex on; } location /docs/ { alias docs/; } location ~* \\.(png|svg|ico)$ { add_header Cache-Control \"public\"; } } }" =
      some [] := by
  decide +kernel

/-! ## 3. The user file is read line by line, in order (R16) -/

/-- The entries of a user file are those of its first line followed by those of the rest: the
file's order is kept. -/
theorem parseUsers_append (a b : Bytes) : parseUsers (a ++ 10 :: b) = parseUsers a ++ parseUsers b := by
  unfold parseUsers
  rw [splitOnByte_append_sep_r, List.filterMap_append]

/-- A single line gives at most one entry. -/
theorem parseUsers_line (l : Bytes) (hl : (10 : UInt8) ∉ l) : (parseUsers l).length ≤ 1 := by
  unfold parseUsers
  rw [splitOnByte_single_r 10 l hl]
  simp only [List.filterMap_cons, List.filterMap_nil]
  split <;> simp

/-! ## 4. Finitely many matcher states (R6) -/

/-- **No regex makes the matcher's work grow with the input**: for every regex, the state the
matcher holds after any prefix of the input is one of an explicit finite list
(`Re.derivStates`), its size is at most `stateBound`, and each matching step builds a term of at
most `2 · stateBound²` nodes. The bound depends on the pattern only (it can be exponential in its
size; compiled regexes have at most `maxReSize` nodes). -/
theorem regex_finite_states (r : Re) :
    (∀ w : Bytes, r.matchB w = (r.derivs w).nullable) ∧
    (∀ w : Bytes, r.derivs w ∈ r.derivStates) ∧
    (∀ w : Bytes, (r.derivs w).size ≤ r.stateBound) ∧
    (∀ (w : Bytes) (x : UInt8), ((r.derivs w).deriv x).size ≤ 2 * r.stateBound * r.stateBound) :=
  ⟨matchB_eq_derivs r, derivs_mem_derivStates r, derivs_size r, derivs_deriv_size r⟩

end LeanNginx.Spec
