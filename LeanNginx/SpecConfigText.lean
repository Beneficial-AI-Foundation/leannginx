import LeanNginx.SpecConfig
import LeanNginx.Prefix
/-!
# The configuration text decides `root`, `alias`, the user file and the location head

R27 ties `auth_basic` to the text. This file does the same for the other directives a request's
answer depends on most: the location modifier and URI (`location = /x`, `^~ /x`, `/x`, `~ re`,
`~* re`, as the nginx documentation lists them), `root`, `alias` and `auth_basic_user_file`. A
single-valued directive's value is the first argument of its (only: a second one is refused as
duplicate) directive in the nearest block that writes it (location, else server, else `http`), as
nginx's inheritance rule says. Then the `-p` prefix: the server runs `absolutize pfx` of the
elaborated configuration, which makes a relative `root`/`alias` relative to the prefix and gives
the `http` level the default `root html`.

The specification side (`argOf`, `LocHeadText`, `resolveIn`'s two cases) is written from the
nginx documentation, not from the elaborator's code.
-/

namespace LeanNginx.Spec
open LeanNginx LeanNginx.Proofs

/-- The value the text of a block gives the single-valued directive named `n`: the first argument
of its first `n` directive. -/
def argOf (n : Bytes) (body : List Directive) : Option Bytes :=
  (body.find? (·.name == n)).bind (·.args.head?)

/-- The head of a `location` directive as the nginx documentation describes it:
`location [ = | ~ | ~* | ^~ ] uri`. No modifier: a prefix location (`@name` locations are not
supported); `=`: exact; `^~`: prefix that stops the regex search; `~`/`~*`: a regular expression,
case-sensitive or not, compiled by `compileRegex` (whose meaning R6 states). -/
def LocHeadText (args : List Bytes) (kind : LocKind) (uri : Bytes) : Prop :=
  (∃ u, args = [u] ∧ u.head? ≠ some 64 ∧ kind = .pre ∧ uri = u) ∨
  (∃ u, args = [b!"=", u] ∧ kind = .exact ∧ uri = u) ∨
  (∃ u, args = [b!"^~", u] ∧ kind = .noRegex ∧ uri = u) ∨
  (∃ u re, args = [b!"~", u] ∧ compileRegex false u = .ok re ∧ kind = .regex re ∧ uri = u) ∨
  (∃ u re, args = [b!"~*", u] ∧ compileRegex true u = .ok re ∧ kind = .regex re ∧ uri = u)

theorem beq_bytes {a b : Bytes} (h : (a == b) = true) : a = b := by simpa using h

theorem locHead_text (args : List Bytes) (kind : LocKind) (uri : Bytes)
    (h : locHead args = .ok (kind, uri)) : LocHeadText args kind uri := by
  match args, h with
  | [u], h =>
    simp only [locHead] at h
    by_cases hc : (u.head? == some 64) = true
    · rw [if_pos hc] at h; cases h
    · rw [if_neg hc] at h; cases h
      exact .inl ⟨_, rfl, fun e => hc (by simp [e]), rfl, rfl⟩
  | [m, u], h =>
    simp only [locHead] at h
    by_cases h1 : (m == b!"=") = true
    · rw [if_pos h1] at h; cases h; cases beq_bytes h1; exact .inr (.inl ⟨_, rfl, rfl, rfl⟩)
    rw [if_neg h1] at h
    by_cases h2 : (m == b!"^~") = true
    · rw [if_pos h2] at h; cases h; cases beq_bytes h2; exact .inr (.inr (.inl ⟨_, rfl, rfl, rfl⟩))
    rw [if_neg h2] at h
    by_cases h3 : (m == b!"~" || m == b!"~*") = true
    · rw [if_pos h3] at h
      cases hre : compileRegex (m == b!"~*") u with
      | error e => rw [hre] at h; cases h
      | ok re =>
        rw [hre] at h; cases h
        rcases Bool.or_eq_true_iff.mp h3 with hm | hm <;> cases beq_bytes hm
        · exact .inr (.inr (.inr (.inl ⟨_, re, rfl, hre, rfl, rfl⟩)))
        · exact .inr (.inr (.inr (.inr ⟨_, re, rfl, hre, rfl, rfl⟩)))
    · rw [if_neg h3] at h; cases h
  | [], h => simp [locHead] at h
  | _ :: _ :: _ :: _, h => simp [locHead] at h

/-! ## Single-valued settings: the nearest written value -/

theorem pathArg_args (d : Directive) (a : Bytes) (h : pathArg d = .ok a) : d.args = [a] := by
  simp only [pathArg, ebind_ok] at h
  obtain ⟨a', ha, h⟩ := h
  split at h
  · simp [ethrow_ok] at h
  · simp only [epure_ok] at h; subst h; exact ((oneArg_ok d _).mp ha).1

/-- A fold over a block's directives sets a single-valued setting `F` exactly from the text. -/
theorem fold_arg {σ : Type} (step : σ → Directive → Except String σ) (S : σ → Settings)
    (hs : SettingsStep step S) (k0 : Known) (hk0 : k0.isSetting = true) (F : Settings → Option Bytes)
    (hset : ∀ d s s', elabSetting k0 d s = .ok s' → ∃ a, d.args.head? = some a ∧ F s = none ∧ F s' = some a)
    (hother : ∀ k d s s', k ≠ k0 → elabSetting k d s = .ok s' → F s' = F s) :
    ∀ (body : List Directive) (x x' : σ), foldBody step x body = .ok x' →
      F (S x') = (F (S x) <|> argOf k0.name body)
  | [], x, x', h => by
    simp [foldBody] at h; subst h; simp [argOf, orElse_none_right]
  | d :: ds, x, x', h => by
    obtain ⟨x1, h1, h2⟩ := (foldBody_cons step x d ds x').mp h
    rw [fold_arg step S hs k0 hk0 F hset hother ds x1 x' h2]
    by_cases hd : d.name = k0.name
    · have hfind : argOf k0.name (d :: ds) = d.args.head? := by simp [argOf, hd]
      rw [hfind]
      rcases hs x d x1 h1 with ⟨k, hn, hk⟩ | ⟨_, hns⟩
      · have : k = k0 := Known.name_inj _ _ (hn.trans hd)
        subst this
        obtain ⟨a, ha, h0, h1'⟩ := hset d _ _ hk
        rw [h1', h0, ha]; rfl
      · have := hns k0 (by rw [hd, Known.ofName_self])
        rw [hk0] at this; cases this
    · have hfind : argOf k0.name (d :: ds) = argOf k0.name ds := by simp [argOf, hd]
      rw [hfind]
      rcases hs x d x1 h1 with ⟨k, hn, hk⟩ | ⟨he, _⟩
      · have hka : k ≠ k0 := fun e => hd (e ▸ hn).symm
        rw [hother k d _ _ hka hk]
      · rw [he]

theorem elabSetting_root_set (d : Directive) (s s' : Settings) (h : elabSetting .root d s = .ok s') :
    ∃ a, d.args.head? = some a ∧ s.root = none ∧ s'.root = some a := by
  simp only [elabSetting, ebind_ok, epure_ok, setOnce_ok] at h
  obtain ⟨a, ha, v, ⟨h0, rfl⟩, rfl⟩ := h
  exact ⟨a, by rw [pathArg_args d a ha]; rfl, h0, rfl⟩

theorem elabSetting_root_other (k : Known) (d : Directive) (s s' : Settings) (hk : k ≠ .root)
    (h : elabSetting k d s = .ok s') : s'.root = s.root := by
  revert h
  cases k <;> simp [elabSetting, ebind_ok, emap_ok, epure_ok, setOnce_ok, ethrow_ok, -Bool.exists_bool] at hk ⊢
  all_goals (repeat' constructor) <;> intros <;> subst_vars <;> try rfl

theorem elabSetting_userFile_set (d : Directive) (s s' : Settings)
    (h : elabSetting .authBasicUserFile d s = .ok s') :
    ∃ a, d.args.head? = some a ∧ s.authUserFile = none ∧ s'.authUserFile = some a := by
  simp only [elabSetting, ebind_ok, epure_ok, setOnce_ok] at h
  obtain ⟨a, ha, v, ⟨h0, rfl⟩, rfl⟩ := h
  exact ⟨a, by rw [((oneArg_ok d a).mp ha).1]; rfl, h0, rfl⟩

theorem elabSetting_userFile_other (k : Known) (d : Directive) (s s' : Settings)
    (hk : k ≠ .authBasicUserFile) (h : elabSetting k d s = .ok s') :
    s'.authUserFile = s.authUserFile := by
  revert h
  cases k <;> simp [elabSetting, ebind_ok, emap_ok, epure_ok, setOnce_ok, ethrow_ok, -Bool.exists_bool] at hk ⊢
  all_goals (repeat' constructor) <;> intros <;> subst_vars <;> try rfl

theorem fold_root {σ : Type} (step : σ → Directive → Except String σ) (S : σ → Settings)
    (hs : SettingsStep step S) (body : List Directive) (x x' : σ) (h : foldBody step x body = .ok x') :
    (S x').root = ((S x).root <|> argOf b!"root" body) :=
  fold_arg step S hs .root rfl (·.root) elabSetting_root_set elabSetting_root_other body x x' h

theorem fold_userFile {σ : Type} (step : σ → Directive → Except String σ) (S : σ → Settings)
    (hs : SettingsStep step S) (body : List Directive) (x x' : σ) (h : foldBody step x body = .ok x') :
    (S x').authUserFile = ((S x).authUserFile <|> argOf b!"auth_basic_user_file" body) :=
  fold_arg step S hs .authBasicUserFile rfl (·.authUserFile) elabSetting_userFile_set
    elabSetting_userFile_other body x x' h

/-! ## A location's own directives: `alias`, and the head is kept -/

theorem locOwn_alias (r : Bool) (k : Known) (d : Directive) (l l' : Location)
    (h : locOwn r k d l = .ok l') :
    (k = .alias → ∃ a, d.args.head? = some a ∧ l.alias = none ∧ l'.alias = some a) ∧
    (k ≠ .alias → l'.alias = l.alias) := by
  constructor
  · rintro rfl
    simp only [locOwn, ebind_ok, epure_ok, setOnce_ok] at h
    obtain ⟨a, ha, v, ⟨h0, rfl⟩, rfl⟩ := h
    exact ⟨a, by rw [pathArg_args d a ha]; rfl, h0, rfl⟩
  · intro hk
    revert h
    cases k <;> simp [locOwn, notAllowed, ebind_ok, emap_ok, epure_ok, setOnce_ok, ethrow_ok,
      -Bool.exists_bool] at hk ⊢
    all_goals (repeat' constructor) <;> intros <;> subst_vars <;> try rfl
    all_goals (rename_i hh; split at hh <;> simp [ethrow_ok, ebind_ok, epure_ok, emap_ok, setOnce_ok] at hh)
    all_goals (obtain ⟨_, _, hh⟩ := hh; subst hh; rfl)

theorem locOwn_head (r : Bool) (k : Known) (d : Directive) (l l' : Location)
    (h : locOwn r k d l = .ok l') : l'.kind = l.kind ∧ l'.uri = l.uri := by
  revert h
  cases k <;> simp [locOwn, notAllowed, ebind_ok, emap_ok, epure_ok, setOnce_ok, ethrow_ok,
    -Bool.exists_bool]
  all_goals (repeat' intro)
  all_goals (try subst_vars)
  all_goals (try exact ⟨rfl, rfl⟩)
  all_goals (rename_i hh; split at hh <;> simp [ethrow_ok, ebind_ok, epure_ok, emap_ok, setOnce_ok] at hh)
  all_goals (obtain ⟨_, _, hh⟩ := hh; subst hh; exact ⟨rfl, rfl⟩)

theorem alias_name : Known.alias.name = b!"alias" := rfl

theorem locStep_alias_head (r : Bool) (l : Location) (d : Directive) (l' : Location)
    (h : locStep r l d = .ok l') :
    (d.name = b!"alias" → ∃ a, d.args.head? = some a ∧ l.alias = none ∧ l'.alias = some a) ∧
    (d.name ≠ b!"alias" → l'.alias = l.alias) ∧ l'.kind = l.kind ∧ l'.uri = l.uri := by
  obtain ⟨o, hc, h, _⟩ := step_classify _ _ _ _ h
  have hk := classify_ok _ _ _ hc
  cases o with
  | none =>
    simp only [epure_ok] at h; subst h
    refine ⟨fun hn => ?_, fun _ => rfl, rfl, rfl⟩
    have := hk.2.2 rfl
    rw [hn, ← alias_name, Known.ofName_self] at this; cases this
  | some k =>
    obtain ⟨hn, _⟩ := hk.2.1 k rfl
    simp only at h
    split at h
    · rename_i hs
      rw [emap_ok] at h; obtain ⟨s, _, rfl⟩ := h
      refine ⟨fun e => ?_, fun _ => rfl, rfl, rfl⟩
      rw [← hn, ← alias_name] at e; rw [Known.name_inj _ _ e] at hs; cases hs
    · rw [emap_ok] at h; obtain ⟨l2, h2, rfl⟩ := h
      have := locOwn_alias r k d l l2 h2
      have hh := locOwn_head r k d l l2 h2
      refine ⟨fun e => this.1 ?_, fun e => this.2 ?_, hh.1, hh.2⟩
      · rw [← hn, ← alias_name] at e; exact Known.name_inj _ _ e
      · intro hk'; subst hk'; exact e hn.symm

theorem locFold_alias_head (r : Bool) :
    ∀ (body : List Directive) (l l' : Location), foldBody (locStep r) l body = .ok l' →
      l'.alias = (l.alias <|> argOf b!"alias" body) ∧ l'.kind = l.kind ∧ l'.uri = l.uri
  | [], l, l', h => by simp [foldBody] at h; subst h; simp [argOf, orElse_none_right]
  | d :: ds, l, l', h => by
    obtain ⟨l1, h1, h2⟩ := (foldBody_cons _ l d ds l').mp h
    obtain ⟨ih, hk, hu⟩ := locFold_alias_head r ds l1 l' h2
    obtain ⟨hA, hB, hk1, hu1⟩ := locStep_alias_head r l d l1 h1
    refine ⟨?_, hk.trans hk1, hu.trans hu1⟩
    rw [ih]
    by_cases hd : d.name = b!"alias"
    · obtain ⟨a, ha, h0, he⟩ := hA hd
      have : argOf b!"alias" (d :: ds) = some a := by simp [argOf, hd, ha]
      rw [this, he, h0]; rfl
    · have : argOf b!"alias" (d :: ds) = argOf b!"alias" ds := by simp [argOf, hd]
      rw [this, hB hd]

/-- **A location is what its text says**: its modifier and URI are the head as nginx documents
it, and its `root`, `alias`, `auth_basic_user_file` and `auth_basic` are the ones written in its
block. -/
theorem elabLocation_text (d : Directive) (l : Location) (h : elabLocation d = .ok l) :
    ∃ body, d.block = some body ∧ LocHeadText d.args l.kind l.uri ∧
      l.s.root = argOf b!"root" body ∧ l.alias = argOf b!"alias" body ∧
      l.s.authUserFile = argOf b!"auth_basic_user_file" body ∧ l.s.authBasic = authOf body := by
  obtain ⟨body, hb, kind, uri, hh, hf⟩ := elabLocation_ok d l h
  obtain ⟨ha, hk, hu⟩ := locFold_alias_head _ body _ l hf
  refine ⟨body, hb, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hk, hu]; exact locHead_text _ _ _ hh
  · rw [fold_root _ (·.s) (locStep_settings _) body _ l hf]; exact orElse_none_left _
  · rw [ha]; exact orElse_none_left _
  · rw [fold_userFile _ (·.s) (locStep_settings _) body _ l hf]; exact orElse_none_left _
  · rw [fold_auth _ (·.s) (locStep_settings _) body _ l hf]; exact orElse_none_left _

/-! ## The whole configuration, and what the server runs -/

theorem Forall2.map_right {α β γ : Type} {R : α → β → Prop} {S : α → γ → Prop} (f : β → γ)
    (h : ∀ a b, R a b → S a (f b)) : ∀ {as bs}, Forall2 R as bs → Forall2 S as (bs.map f)
  | _, _, .nil => .nil
  | _, _, .cons hab hr => .cons (h _ _ hab) (Forall2.map_right f h hr)

/-- **The configuration's text decides `root`, `alias`, the user file, `auth_basic` and the
location heads.** If `nginx -t` accepts it: one `http` block; its servers are the `server` blocks
in order, each server's locations its `location` blocks in order; each location's modifier and
URI are its head as documented (`LocHeadText`), its `alias` is the one in its block, and its
effective `root`, `auth_basic_user_file` and `auth_basic` are the ones written nearest: in the
location's block, else the server's, else the `http` block (for a request that matches no
location, the server's, else the `http` block's). -/
theorem elabConfig_text_faithful (ds : List Directive) (cfg : Config) (w : List String)
    (h : elabConfig ds = .ok (cfg, w)) :
    ∃ hd hb, httpDirs ds = [hd] ∧ hd.block = some hb ∧
      Forall2 (fun sd sv => ∃ sb, sd.block = some sb ∧
          (effective cfg.http sv defaultLocation).root = (argOf b!"root" sb <|> argOf b!"root" hb) ∧
          (effective cfg.http sv defaultLocation).authUserFile =
            (argOf b!"auth_basic_user_file" sb <|> argOf b!"auth_basic_user_file" hb) ∧
          (effective cfg.http sv defaultLocation).authBasic = (authOf sb <|> authOf hb) ∧
          Forall2 (fun ld l => ∃ lb, ld.block = some lb ∧ LocHeadText ld.args l.kind l.uri ∧
              (effective cfg.http sv l).root =
                (argOf b!"root" lb <|> (argOf b!"root" sb <|> argOf b!"root" hb)) ∧
              (effective cfg.http sv l).authUserFile = (argOf b!"auth_basic_user_file" lb <|>
                (argOf b!"auth_basic_user_file" sb <|> argOf b!"auth_basic_user_file" hb)) ∧
              (effective cfg.http sv l).authBasic = (authOf lb <|> (authOf sb <|> authOf hb)) ∧
              l.alias = argOf b!"alias" lb)
            (locDirs sb) sv.locations)
        (serverDirs hb) cfg.http.servers := by
  obtain ⟨st, hst, hhttp, rfl, _⟩ := elabConfig_ok ds cfg w h
  rcases mainFold_http ds {} st hst with ⟨e, _, _⟩ | ⟨_, _, hd, hds, hh⟩
  · rw [hhttp] at e; cases e
  obtain ⟨hb, _, hblk, hf⟩ := elabHttp_ok hd _ hh
  have hroot : st.cfg.http.s.root = argOf b!"root" hb := by
    rw [fold_root _ HttpConf.s httpStep_settings hb {} _ hf]; exact orElse_none_left _
  have huf : st.cfg.http.s.authUserFile = argOf b!"auth_basic_user_file" hb := by
    rw [fold_userFile _ HttpConf.s httpStep_settings hb {} _ hf]; exact orElse_none_left _
  have hauth : st.cfg.http.s.authBasic = authOf hb := by
    rw [fold_auth _ HttpConf.s httpStep_settings hb {} _ hf]; exact orElse_none_left _
  obtain ⟨svs, hsvs, he⟩ := httpFold_servers hb {} _ hf
  refine ⟨hd, hb, hds, hblk, ?_⟩
  have he' : st.cfg.http.servers = svs := by rw [he]; rfl
  rw [he']
  refine Forall2.imp ?_ hsvs
  rintro sd sv ⟨sv0, hsv0, hsv⟩
  have hss : sv.s = sv0.s := (congrArg Server.s hsv).trans rfl
  have hsl : sv.locations = sv0.locations := (congrArg Server.locations hsv).trans rfl
  obtain ⟨sb, _, hsb, sv1, hf1, hs1, hl1⟩ := elabServer_ok sd sv0 hsv0
  have hsroot : sv.s.root = argOf b!"root" sb := by
    rw [hss, hs1, fold_root _ Server.s serverStep_settings sb {} sv1 hf1]; exact orElse_none_left _
  have hsuf : sv.s.authUserFile = argOf b!"auth_basic_user_file" sb := by
    rw [hss, hs1, fold_userFile _ Server.s serverStep_settings sb {} sv1 hf1]
    exact orElse_none_left _
  have hsauth : sv.s.authBasic = authOf sb := by
    rw [hss, hs1, fold_auth _ Server.s serverStep_settings sb {} sv1 hf1]; exact orElse_none_left _
  obtain ⟨ls, hls, hle⟩ := serverFold_locs sb {} sv1 hf1
  refine ⟨sb, hsb, ?_, ?_, ?_, ?_⟩
  · show (none <|> (sv.s.root <|> st.cfg.http.s.root)) = _
    rw [orElse_none_left, hsroot, hroot]
  · show (none <|> (sv.s.authUserFile <|> st.cfg.http.s.authUserFile)) = _
    rw [orElse_none_left, hsuf, huf]
  · show (none <|> (sv.s.authBasic <|> st.cfg.http.s.authBasic)) = _
    rw [orElse_none_left, hsauth, hauth]
  · have : sv.locations = ls := by rw [hsl, hl1, hle]; rfl
    rw [this]
    refine Forall2.imp ?_ hls
    intro ld l hl
    obtain ⟨lb, hlb, hhead, hlr, hla, hlu, hlauth⟩ := elabLocation_text ld l hl
    refine ⟨lb, hlb, hhead, ?_, ?_, ?_, hla⟩
    · show (l.s.root <|> (sv.s.root <|> st.cfg.http.s.root)) = _
      rw [hlr, hsroot, hroot]
    · show (l.s.authUserFile <|> (sv.s.authUserFile <|> st.cfg.http.s.authUserFile)) = _
      rw [hlu, hsuf, huf]
    · show (l.s.authBasic <|> (sv.s.authBasic <|> st.cfg.http.s.authBasic)) = _
      rw [hlauth, hsauth, hauth]

/-- `resolveIn` as nginx documents relative paths: an absolute path is kept, any other is taken
relative to the directory (`dir/p`). -/
theorem resolveIn_spec (dir p : Bytes) :
    (p.head? = some 47 → resolveIn dir p = p) ∧ (p.head? ≠ some 47 → resolveIn dir p = dir ++ [47] ++ p) := by
  constructor
  · intro h; simp [resolveIn, isAbs, h]
  · intro h; simp [resolveIn, isAbs, h]

/-- What `absolutize` does to the settings a request sees: the effective `root` is the written
one resolved against the prefix (`html` when none is written), and the user file and
`auth_basic` are unchanged. -/
theorem absolutize_effective (pfx : Bytes) (cfg : Config) (sv : Server) (l : Location) :
    (effective (absolutize pfx cfg).http (absServer pfx sv) (absLocation pfx l)).root =
        some (resolveIn pfx (((effective cfg.http sv l).root).getD defaultRoot)) ∧
    (effective (absolutize pfx cfg).http (absServer pfx sv) (absLocation pfx l)).authUserFile =
        (effective cfg.http sv l).authUserFile ∧
    (effective (absolutize pfx cfg).http (absServer pfx sv) (absLocation pfx l)).authBasic =
        (effective cfg.http sv l).authBasic := by
  refine ⟨?_, rfl, rfl⟩
  simp only [effective, Settings.merge, absolutize, absServer, absLocation, absSettings]
  generalize l.s.root = a
  generalize sv.s.root = b
  generalize cfg.http.s.root = c
  cases a <;> cases b <;> cases c <;> rfl

/-- **What the server runs is what the text says** (`lnginx -p pfx`). For an accepted
configuration, the configuration the server uses (`absolutize pfx`) has the servers and locations
of the text, in order; each location's head is as written (`LocHeadText`); its `alias` is the
written one resolved against the prefix; its effective `root` is the nearest written one (else
`html`) resolved against the prefix; its `auth_basic_user_file` and `auth_basic` are the nearest
written ones. -/
theorem absolutize_text_faithful (pfx : Bytes) (ds : List Directive) (cfg : Config) (w : List String)
    (h : elabConfig ds = .ok (cfg, w)) :
    ∃ hd hb, httpDirs ds = [hd] ∧ hd.block = some hb ∧
      Forall2 (fun sd sv => ∃ sb, sd.block = some sb ∧
          (effective (absolutize pfx cfg).http sv defaultLocation).root =
            some (resolveIn pfx ((argOf b!"root" sb <|> argOf b!"root" hb).getD defaultRoot)) ∧
          (effective (absolutize pfx cfg).http sv defaultLocation).authUserFile =
            (argOf b!"auth_basic_user_file" sb <|> argOf b!"auth_basic_user_file" hb) ∧
          (effective (absolutize pfx cfg).http sv defaultLocation).authBasic = (authOf sb <|> authOf hb) ∧
          Forall2 (fun ld l => ∃ lb, ld.block = some lb ∧ LocHeadText ld.args l.kind l.uri ∧
              (effective (absolutize pfx cfg).http sv l).root = some (resolveIn pfx
                ((argOf b!"root" lb <|> (argOf b!"root" sb <|> argOf b!"root" hb)).getD defaultRoot)) ∧
              (effective (absolutize pfx cfg).http sv l).authUserFile =
                (argOf b!"auth_basic_user_file" lb <|>
                  (argOf b!"auth_basic_user_file" sb <|> argOf b!"auth_basic_user_file" hb)) ∧
              (effective (absolutize pfx cfg).http sv l).authBasic =
                (authOf lb <|> (authOf sb <|> authOf hb)) ∧
              l.alias = (resolveIn pfx ·) <$> argOf b!"alias" lb)
            (locDirs sb) sv.locations)
        (serverDirs hb) (absolutize pfx cfg).http.servers := by
  obtain ⟨hd, hb, hds, hblk, hF⟩ := elabConfig_text_faithful ds cfg w h
  refine ⟨hd, hb, hds, hblk, ?_⟩
  refine Forall2.map_right (absServer pfx) ?_ hF
  rintro sd sv ⟨sb, hsb, h1, h2, h3, hL⟩
  have hD := absolutize_effective pfx cfg sv defaultLocation
  have hdef : absLocation pfx defaultLocation = defaultLocation := rfl
  rw [hdef] at hD
  refine ⟨sb, hsb, by rw [hD.1, h1], by rw [hD.2.1, h2], by rw [hD.2.2, h3], ?_⟩
  refine Forall2.map_right (absLocation pfx) ?_ hL
  rintro ld l ⟨lb, hlb, hh, hr, hu, ha, hal⟩
  have hE := absolutize_effective pfx cfg sv l
  exact ⟨lb, hlb, hh, by rw [hE.1, hr], by rw [hE.2.1, hu], by rw [hE.2.2, ha],
    by show (resolveIn pfx ·) <$> l.alias = _; rw [hal]⟩

/-! ## The deployed hackme.click configuration -/

/-- A location's modifier as written (`""` for a plain prefix; `~` for both regex forms). -/
def kindTag : LocKind → Bytes
  | .exact => b!"=" | .noRegex => b!"^~" | .pre => b!"" | .regex _ => b!"~"

/-- `~/src/hackme-click/conf/nginx.conf` as deployed: `__HOST__` replaced by `hackme.click`, the
`#SSL` lines enabled, comments dropped, and its `include mime.types` left out (the IO layer
expands it into a `types` block). -/
def hackmeConf : Bytes := b!"worker_processes 1;
events { worker_connections 1024; }
http {
  default_type application/octet-stream;
  access_log logs/access.log;
  keepalive_timeout 65;
  client_max_body_size 64k;
  gzip on;
  gzip_types text/css text/plain application/javascript application/json image/svg+xml;
  gzip_vary on;
  server {
    listen 80;
    listen 443 ssl;
    ssl_certificate certs/fullchain.pem;
    ssl_certificate_key certs/privkey.pem;
    server_name hackme.click;
    root html;
    index index.html;
    add_header X-Content-Type-Options \"nosniff\";
    add_header X-Frame-Options \"DENY\";
    add_header Referrer-Policy \"no-referrer\";
    add_header Content-Security-Policy \"default-src 'self'; img-src 'self' data:; style-src 'self'; script-src 'none'; frame-ancestors 'none'; base-uri 'none'; form-action 'none'\";
    location = / { try_files /q/$args.html /index.html; }
    location ^~ /vault/ { auth_basic \"vault\"; auth_basic_user_file htpasswd-vault; }
    location ^~ /staff/ { auth_basic \"staff\"; auth_basic_user_file htpasswd-staff; try_files $uri $uri.html =404; }
    location /files/ { autoindex on; }
    location /docs/ { alias docs/; }
    location ~* \\.(png|svg|ico)$ { add_header Cache-Control \"public, max-age=86400\"; }
    location = /health { default_type text/plain; return 200 \"ok\\n\"; }
    location /.well-known/acme-challenge/ { default_type text/plain; }
    error_page 404 /404.html;
  }
  server {
    listen 80;
    listen 443 ssl;
    ssl_certificate certs/fullchain.pem;
    ssl_certificate_key certs/privkey.pem;
    server_name other.hackme.click;
    return 404;
  }
}"

/-- What a request's answer depends on, per location: modifier, URI, effective `auth_basic`, user
file and `root`, and `alias`. -/
structure LocView where
  tag : Bytes
  uri : Bytes
  auth : Option (Option Bytes)
  userFile : Option Bytes
  root : Option Bytes
  alias : Option Bytes
  deriving DecidableEq

/-- Per server: names, ports (with TLS or not), server-level `return`, locations. -/
structure ServerView where
  names : List Bytes
  ports : List (Nat × Bool)
  ret : Option (Nat × Option Bytes)
  locs : List LocView
  deriving DecidableEq

/-- The view of the configuration the server runs with prefix `pfx`. -/
def serverView (pfx : Bytes) (c : Config) : List ServerView :=
  let c' := absolutize pfx c
  c'.http.servers.map fun sv => ⟨sv.names, sv.listens.map (fun l => (l.port, l.ssl)), sv.ret,
    sv.locations.map fun l => ⟨kindTag l.kind, l.uri, (effective c'.http sv l).authBasic,
      (effective c'.http sv l).authUserFile, (effective c'.http sv l).root, l.alias⟩⟩

/-- **The deployed hackme.click configuration, as the server runs it** (`lnginx -p /srv/hackme`):
accepted; two servers (`hackme.click` and `other.hackme.click`, both on 80 and 443 with TLS, the
second answering 404 to everything); in the first, `/vault/` and `/staff/` are `^~` locations
guarded by their own realm and user file, every location serves from `/srv/hackme/html` except
`/docs/`, which is an alias for `/srv/hackme/docs/`, and no other location has `auth_basic` or a
user file. (Replaces an older vector that pinned a previous version, with `location /admin/`.) -/
theorem vector_hackme_config :
    (cfgOf hackmeConf).map (serverView b!"/srv/hackme") =
    some [⟨[b!"hackme.click"], [(80, false), (443, true)], none,
            [⟨b!"=", b!"/", none, none, some b!"/srv/hackme/html", none⟩,
             ⟨b!"^~", b!"/vault/", some (some b!"vault"), some b!"htpasswd-vault",
               some b!"/srv/hackme/html", none⟩,
             ⟨b!"^~", b!"/staff/", some (some b!"staff"), some b!"htpasswd-staff",
               some b!"/srv/hackme/html", none⟩,
             ⟨b!"", b!"/files/", none, none, some b!"/srv/hackme/html", none⟩,
             ⟨b!"", b!"/docs/", none, none, some b!"/srv/hackme/html", some b!"/srv/hackme/docs/"⟩,
             ⟨b!"~", b!"\\.(png|svg|ico)$", none, none, some b!"/srv/hackme/html", none⟩,
             ⟨b!"=", b!"/health", none, none, some b!"/srv/hackme/html", none⟩,
             ⟨b!"", b!"/.well-known/acme-challenge/", none, none, some b!"/srv/hackme/html", none⟩]⟩,
          ⟨[b!"other.hackme.click"], [(80, false), (443, true)], some (404, none), []⟩] := by
  decide +kernel

end LeanNginx.Spec
