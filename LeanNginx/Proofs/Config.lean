import LeanNginx.Route

set_option linter.unusedSimpArgs false
/-! Supporting lemmas for `LeanNginx/SpecConfig.lean`: the configuration elaborator. -/
namespace LeanNginx.Proofs
open LeanNginx

/-! ## Helpers for vectors -/

/-- Parse and elaborate a configuration text (no `include`). -/
def elabText (t : Bytes) : Except String (Config × List String) := parseDirectives t >>= elabConfig

/-- Whether `nginx -t` accepts the text. -/
def elabOk (t : Bytes) : Bool := match elabText t with | .ok _ => true | .error _ => false

/-- The elaborated configuration, if accepted. -/
def cfgOf (t : Bytes) : Option Config := match elabText t with | .ok (c, _) => some c | .error _ => none

/-- The locations of the first server, if accepted. -/
def firstLocs (t : Bytes) : Option (List Location) :=
  (cfgOf t).bind fun c => c.http.servers.head?.map (·.locations)

/-! ## `Except` plumbing -/

theorem ebind_ok {ε α β : Type} (x : Except ε α) (f : α → Except ε β) (b : β) :
    (x >>= f) = .ok b ↔ ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x <;> simp [bind, Except.bind]

theorem emap_ok {ε α β : Type} (x : Except ε α) (f : α → β) (b : β) :
    (f <$> x) = .ok b ↔ ∃ a, x = .ok a ∧ f a = b := by
  cases x <;> simp [Functor.map, Except.map]

theorem epure_ok {ε α : Type} (a b : α) : (pure a : Except ε α) = .ok b ↔ a = b := by
  simp [pure, Except.pure]

theorem ethrow_ok {ε α : Type} (e : ε) (b : α) : (throw e : Except ε α) ≠ .ok b := by
  simp [throw, throwThe, MonadExceptOf.throw, Except.error]

theorem setOnce_ok {α : Type} (d : Directive) (cur : Option α) (v : α) (r : Option α) :
    setOnce d cur v = .ok r ↔ cur = none ∧ r = some v := by
  cases cur <;> simp [setOnce, eq_comm]

/-! ## Lists of pairs -/

/-- `Forall2 R xs ys`: the lists have the same length and `R` relates the elements at each
position. -/
inductive Forall2 {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | nil : Forall2 R [] []
  | cons {a b as bs} : R a b → Forall2 R as bs → Forall2 R (a :: as) (b :: bs)

theorem Forall2.append {α β : Type} {R : α → β → Prop} :
    ∀ {as bs cs ds}, Forall2 R as bs → Forall2 R cs ds → Forall2 R (as ++ cs) (bs ++ ds)
  | _, _, _, _, .nil, h => h
  | _, _, _, _, .cons r t, h => .cons r (Forall2.append t h)

theorem Forall2.imp {α β : Type} {R S : α → β → Prop} (hrs : ∀ a b, R a b → S a b) :
    ∀ {as bs}, Forall2 R as bs → Forall2 S as bs
  | _, _, .nil => .nil
  | _, _, .cons r t => .cons (hrs _ _ r) (Forall2.imp hrs t)

theorem Forall2.length_eq {α β : Type} {R : α → β → Prop} :
    ∀ {as bs}, Forall2 R as bs → as.length = bs.length
  | _, _, .nil => rfl
  | _, _, .cons _ t => by simp [Forall2.length_eq t]

/-! ## Folding a block -/

theorem foldBody_cons {σ : Type} (step : σ → Directive → Except String σ) (s : σ) (d : Directive)
    (ds : List Directive) (s' : σ) :
    foldBody step s (d :: ds) = .ok s' ↔ ∃ s1, step s d = .ok s1 ∧ foldBody step s1 ds = .ok s' := by
  simp only [foldBody]
  cases step s d <;> simp

/-- Every directive of a block that folded successfully was accepted by its step. -/
theorem foldBody_each {σ : Type} (step : σ → Directive → Except String σ) :
    ∀ (ds : List Directive) (s s' : σ), foldBody step s ds = .ok s' →
      ∀ d ∈ ds, ∃ t t', step t d = .ok t'
  | [], _, _, _, d, hd => by simp at hd
  | c :: cs, s, s', h, d, hd => by
    obtain ⟨s1, h1, h2⟩ := (foldBody_cons step s c cs s').mp h
    cases List.mem_cons.mp hd with
    | inl e => exact ⟨s, s1, e ▸ h1⟩
    | inr e => exact foldBody_each step cs s1 s' h2 d e

/-- An invariant of every step is an invariant of the fold. -/
theorem foldBody_inv {σ : Type} (step : σ → Directive → Except String σ) (P : σ → Prop)
    (hstep : ∀ s d s', P s → step s d = .ok s' → P s') :
    ∀ (ds : List Directive) (s s' : σ), P s → foldBody step s ds = .ok s' → P s'
  | [], s, s', hp, h => by simp [foldBody] at h; exact h ▸ hp
  | c :: cs, s, s', hp, h => by
    obtain ⟨s1, h1, h2⟩ := (foldBody_cons step s c cs s').mp h
    exact foldBody_inv step P hstep cs s1 s' (hstep s c s1 hp h1) h2

/-! ## Directive names -/

theorem Known.ofName_name (n : Bytes) (k : Known) (h : Known.ofName n = some k) : k.name = n := by
  have := List.find?_some h
  simpa using this

theorem Known.ofName_self (k : Known) : Known.ofName k.name = some k := by
  cases k <;> decide +kernel

theorem Known.name_inj (k k' : Known) (h : k.name = k'.name) : k = k' := by
  have h1 := Known.ofName_self k
  rw [h, Known.ofName_self k'] at h1
  exact (Option.some.inj h1).symm

/-- A directive is *accepted* in a block when it is not refused for security and is either
implemented and allowed there, or a listed no-effect knob without a block (never in `events`). -/
def Accepted (ctx : Ctx) (d : Directive) : Prop :=
  securityRejected.lookup d.name = none ∧ argsError d = none ∧
  ((∃ k, Known.ofName d.name = some k ∧ ctx ∈ k.ctxs) ∨
   (Known.ofName d.name = none ∧ ctx ≠ .events ∧
    (d.name ∈ silentDirectives ∨ d.name ∈ ignoredDirectives) ∧ d.block = none))

theorem classify_ok (ctx : Ctx) (d : Directive) (r : Option Known) (h : classify ctx d = .ok r) :
    Accepted ctx d ∧ (∀ k, r = some k → k.name = d.name ∧ ctx ∈ k.ctxs) ∧
    (r = none → Known.ofName d.name = none) := by
  unfold classify at h
  split at h
  · simp at h
  · rename_i hsec
    split at h
    · simp at h
    rename_i hargs
    split at h
    · rename_i k hk
      split at h
      · rename_i hc
        simp only [Except.ok.injEq] at h
        subst h
        refine ⟨⟨hsec, hargs, .inl ⟨k, hk, by simpa using hc⟩⟩, ?_, by simp⟩
        intro k' e
        cases e
        exact ⟨Known.ofName_name _ _ hk, by simpa using hc⟩
      · simp at h
    · rename_i hk
      split at h
      · rename_i hc
        split at h
        · simp at h
        · rename_i hb
          simp only [Except.ok.injEq] at h
          subst h
          simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.or_eq_true, List.contains_iff_mem] at hc
          refine ⟨⟨hsec, hargs, .inr ⟨hk, hc.1, hc.2, by simpa using hb⟩⟩, by simp, fun _ => hk⟩
      · simp at h


/-! ## Argument helpers -/

theorem oneArg_ok (d : Directive) (a : Bytes) : oneArg d = .ok a ↔ d.args = [a] ∧ d.block = none := by
  unfold oneArg
  split
  · rename_i a' h
    rw [h]
    cases hb : d.block <;> simp [eq_comm]
  · rename_i h
    simp only [reduceCtorEq, false_iff, not_and]
    intro e; exact absurd e (h a)

theorem headerArgs_ok (d : Directive) (n v : Bytes) (h : headerArgs d = .ok (n, v)) :
    isToken n = true ∧ validValue v = true ∧ lowerB n ∉ framingHeaders := by
  unfold headerArgs at h
  simp only [ebind_ok] at h
  obtain ⟨_, _, _, _, h⟩ := h
  split at h
  · split at h
    · simp [ethrow_ok, ebind_ok, emap_ok] at h
    · split at h
      · simp [ethrow_ok, ebind_ok, emap_ok] at h
      · rename_i n' v' _ h1 h2
        simp only [epure_ok, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        simp only [Bool.not_eq_true', Bool.and_eq_false_iff, not_or, Bool.not_eq_false] at h1
        exact ⟨h1.1, h1.2, by simpa using h2⟩
  · simp [ethrow_ok, ebind_ok, emap_ok] at h
  · simp [ethrow_ok, ebind_ok, emap_ok] at h

theorem errorPageCodes_ok : ∀ (cs : List Bytes) (ks : List Nat), errorPageCodes cs = .ok ks →
    ∀ k ∈ ks, errorPageCodeOk k = true
  | [], ks, h => by simp [errorPageCodes] at h; subst h; simp
  | c :: cs, ks, h => by
    unfold errorPageCodes at h
    split at h
    · split at h
      · rename_i k _ hk
        rw [emap_ok] at h
        obtain ⟨ks', h', rfl⟩ := h
        intro x hx
        cases List.mem_cons.mp hx with
        | inl e => exact e ▸ hk
        | inr e => exact errorPageCodes_ok cs ks' h' x e
      · simp at h
    · simp at h

theorem errorPageArgs_ok (d : Directive) (ps : List (Nat × Bytes)) (h : errorPageArgs d = .ok ps) :
    ∀ p ∈ ps, errorPageCodeOk p.1 = true := by
  unfold errorPageArgs at h
  simp only [ebind_ok, emap_ok, epure_ok] at h
  obtain ⟨_, _, _, _, ks, hks, h⟩ := h
  subst h; intro p hp; obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hp
  exact errorPageCodes_ok _ ks hks k hk

/-! ## Settings directives -/

/-- Only `auth_basic` changes `authBasic`. -/
theorem elabSetting_authBasic (k : Known) (d : Directive) (s s' : Settings) (hk : k ≠ .authBasic)
    (h : elabSetting k d s = .ok s') : s'.authBasic = s.authBasic := by
  revert h
  cases k <;> simp [elabSetting, ebind_ok, emap_ok, epure_ok, setOnce_ok, ethrow_ok, -Bool.exists_bool] at hk ⊢
  all_goals (repeat' constructor) <;> intros <;> subst_vars <;> try rfl

/-- Only `add_header` changes `addHeaders`. -/
theorem elabSetting_addHeaders (k : Known) (d : Directive) (s s' : Settings) (hk : k ≠ .addHeader)
    (h : elabSetting k d s = .ok s') : s'.addHeaders = s.addHeaders := by
  revert h
  cases k <;> simp [elabSetting, ebind_ok, emap_ok, epure_ok, setOnce_ok, ethrow_ok, -Bool.exists_bool] at hk ⊢
  all_goals (repeat' constructor) <;> intros <;> subst_vars <;> try rfl

/-- Only `error_page` changes `errorPages`. -/
theorem elabSetting_errorPages (k : Known) (d : Directive) (s s' : Settings) (hk : k ≠ .errorPage)
    (h : elabSetting k d s = .ok s') : s'.errorPages = s.errorPages := by
  revert h
  cases k <;> simp [elabSetting, ebind_ok, emap_ok, epure_ok, setOnce_ok, ethrow_ok, -Bool.exists_bool] at hk ⊢
  all_goals (repeat' constructor) <;> intros <;> subst_vars <;> try rfl

/-- `auth_basic X` sets `authBasic` (once per block) and nothing else. -/
theorem elabSetting_auth_iff (d : Directive) (s s' : Settings) :
    elabSetting .authBasic d s = .ok s' ↔
      ∃ a, d.args = [a] ∧ d.block = none ∧ s.authBasic = none ∧
        s' = { s with authBasic := some (authArg a) } := by
  simp only [elabSetting, ebind_ok, epure_ok, setOnce_ok, oneArg_ok]
  constructor
  · rintro ⟨a, ⟨h1, h2⟩, v, ⟨h3, rfl⟩, rfl⟩; exact ⟨a, h1, h2, h3, rfl⟩
  · rintro ⟨a, h1, h2, h3, rfl⟩; exact ⟨a, ⟨h1, h2⟩, _, ⟨h3, rfl⟩, rfl⟩

theorem elabSetting_addHeader (d : Directive) (s s' : Settings)
    (h : elabSetting .addHeader d s = .ok s') :
    ∃ n v, headerArgs d = .ok (n, v) ∧ s'.addHeaders = some (s.addHeaders.getD [] ++ [(n, v)]) := by
  simp only [elabSetting, ebind_ok, epure_ok] at h
  obtain ⟨⟨n, v⟩, h1, rfl⟩ := h
  exact ⟨n, v, h1, rfl⟩

theorem elabSetting_errorPage (d : Directive) (s s' : Settings)
    (h : elabSetting .errorPage d s = .ok s') :
    ∃ ps, errorPageArgs d = .ok ps ∧ s'.errorPages = some (s.errorPages.getD [] ++ ps) := by
  simp only [elabSetting, ebind_ok, epure_ok] at h
  obtain ⟨ps, h1, rfl⟩ := h
  exact ⟨ps, h1, rfl⟩


/-! ## Steps

Each level's step either hands the directive to `elabSetting` for that level's settings, or
leaves the settings alone, and in the latter case the directive is not a settings directive. -/

/-- `d` is not a settings directive (`Known.isSetting`). -/
def NotSetting (d : Directive) : Prop := ∀ k, Known.ofName d.name = some k → k.isSetting = false

/-- The shape every step has with respect to the settings `S` of its level. -/
def SettingsStep {σ : Type} (step : σ → Directive → Except String σ) (S : σ → Settings) : Prop :=
  ∀ x d x', step x d = .ok x' →
    (∃ k, k.name = d.name ∧ elabSetting k d (S x) = .ok (S x')) ∨ (S x' = S x ∧ NotSetting d)

theorem bool_false_of_not (b : Bool) (h : ¬ b = true) : b = false := by cases b <;> simp_all

theorem notSetting_of (d : Directive) (k : Known) (hn : k.name = d.name) (hk : k.isSetting = false) :
    NotSetting d := by
  intro k' hk'
  have := Known.ofName_name _ _ hk'
  rw [← hn] at this
  rw [Known.name_inj _ _ this]; exact hk

theorem notSetting_none (d : Directive) (h : Known.ofName d.name = none) : NotSetting d := by
  intro k hk; rw [h] at hk; cases hk

/-- The shared prefix of every step: classify, then dispatch. -/
theorem step_classify {α : Type} (ctx : Ctx) (d : Directive) (f : Option Known → Except String α)
    (x : α) (h : (classify ctx d >>= f) = .ok x) :
    ∃ r, classify ctx d = .ok r ∧ f r = .ok x ∧ Accepted ctx d := by
  rw [ebind_ok] at h
  obtain ⟨r, hc, h⟩ := h
  exact ⟨r, hc, h, (classify_ok _ _ _ hc).1⟩

theorem locStep_ok (r : Bool) (l : Location) (d : Directive) (l' : Location)
    (h : locStep r l d = .ok l') :
    Accepted .location d ∧
    ((∃ k, k.name = d.name ∧ elabSetting k d l.s = .ok l'.s) ∨ (l'.s = l.s ∧ NotSetting d)) := by
  obtain ⟨o, hc, h, hacc⟩ := step_classify _ _ _ _ h
  refine ⟨hacc, ?_⟩
  have hk := classify_ok _ _ _ hc
  cases o with
  | none =>
    simp only [epure_ok] at h; subst h
    exact .inr ⟨rfl, notSetting_none _ (hk.2.2 rfl)⟩
  | some k =>
    obtain ⟨hn, _⟩ := hk.2.1 k rfl
    simp only at h
    split at h
    · rw [emap_ok] at h; obtain ⟨s, hs, rfl⟩ := h; exact .inl ⟨k, hn, hs⟩
    · rw [emap_ok] at h; obtain ⟨_, _, rfl⟩ := h
      exact .inr ⟨rfl, notSetting_of _ _ hn (bool_false_of_not _ ‹_›)⟩

theorem locStep_settings (r : Bool) : SettingsStep (locStep r) (·.s) :=
  fun _ _ _ h => (locStep_ok r _ _ _ h).2

theorem addLocation_ok (sv : Server) (d : Directive) (sv' : Server) (h : addLocation sv d = .ok sv') :
    ∃ l, elabLocation d = .ok l ∧
      ((locKey l).isSome → ∀ l' ∈ sv.locations, locKey l' ≠ locKey l) ∧
      sv' = { sv with locations := sv.locations ++ [l] } := by
  unfold addLocation at h
  rw [ebind_ok] at h
  obtain ⟨l, hl, h⟩ := h
  refine ⟨l, hl, ?_⟩
  split at h
  · simp [ethrow_ok, ebind_ok, emap_ok] at h
  · rename_i hd
    simp only [epure_ok] at h
    refine ⟨?_, h.symm⟩
    intro hs l' hl' he
    apply hd
    simp only [hs, Bool.true_and, List.any_eq_true, decide_eq_true_eq]
    exact ⟨l', hl', he⟩

theorem serverStep_ok (sv : Server) (d : Directive) (sv' : Server)
    (h : serverStep sv d = .ok sv') :
    Accepted .server d ∧
    ((∃ k, k.name = d.name ∧ elabSetting k d sv.s = .ok sv'.s) ∨ (sv'.s = sv.s ∧ NotSetting d)) ∧
    ((d.name = b!"location" ∧ addLocation sv d = .ok sv') ∨
     (d.name ≠ b!"location" ∧ sv'.locations = sv.locations)) := by
  obtain ⟨o, hc, h, hacc⟩ := step_classify _ _ _ _ h
  refine ⟨hacc, ?_⟩
  have hk := classify_ok _ _ _ hc
  have hloc : Known.location.name = b!"location" := rfl
  cases o with
  | none =>
    simp only [epure_ok] at h; subst h
    have hn := hk.2.2 rfl
    refine ⟨.inr ⟨rfl, notSetting_none _ hn⟩, .inr ⟨?_, rfl⟩⟩
    intro e; rw [e, ← hloc, Known.ofName_self] at hn; cases hn
  | some k =>
    obtain ⟨hn, _⟩ := hk.2.1 k rfl
    simp only at h
    split at h
    · rename_i hs
      rw [emap_ok] at h; obtain ⟨s, hs', rfl⟩ := h
      refine ⟨.inl ⟨k, hn, hs'⟩, .inr ⟨?_, rfl⟩⟩
      intro e; rw [← hn, ← hloc] at e; rw [Known.name_inj _ _ e] at hs; cases hs
    · rename_i hs
      split at h
      · rename_i hkl
        subst hkl
        obtain ⟨l, _, _, rfl⟩ := addLocation_ok _ _ _ h
        refine ⟨.inr ⟨rfl, notSetting_of _ _ hn rfl⟩, .inl ⟨hn.symm, ?_⟩⟩
        simp only [addLocation, ebind_ok] at h ⊢
        exact h
      · rename_i hkl
        rw [emap_ok] at h; obtain ⟨_, _, rfl⟩ := h
        refine ⟨.inr ⟨rfl, notSetting_of _ _ hn (bool_false_of_not _ hs)⟩, .inr ⟨?_, rfl⟩⟩
        intro e; rw [← hn, ← hloc] at e; exact hkl (Known.name_inj _ _ e)

theorem serverStep_settings : SettingsStep serverStep (·.s) :=
  fun _ _ _ h => (serverStep_ok _ _ _ h).2.1

theorem httpStep_ok (hc0 : HttpConf) (d : Directive) (hc1 : HttpConf)
    (h : httpStep hc0 d = .ok hc1) :
    Accepted .http d ∧
    ((∃ k, k.name = d.name ∧ elabSetting k d hc0.s = .ok hc1.s) ∨ (hc1.s = hc0.s ∧ NotSetting d)) ∧
    ((d.name = b!"server" ∧ ∃ sv, elabServer d = .ok sv ∧
        hc1.servers = hc0.servers ++ [{ sv with idx := hc0.servers.length }]) ∨
     (d.name ≠ b!"server" ∧ hc1.servers = hc0.servers)) := by
  obtain ⟨o, hc, h, hacc⟩ := step_classify _ _ _ _ h
  refine ⟨hacc, ?_⟩
  have hk := classify_ok _ _ _ hc
  have hsrv : Known.server.name = b!"server" := rfl
  cases o with
  | none =>
    simp only [epure_ok] at h; subst h
    have hn := hk.2.2 rfl
    refine ⟨.inr ⟨rfl, notSetting_none _ hn⟩, .inr ⟨?_, rfl⟩⟩
    intro e; rw [e, ← hsrv, Known.ofName_self] at hn; cases hn
  | some k =>
    obtain ⟨hn, _⟩ := hk.2.1 k rfl
    simp only at h
    split at h
    · rename_i hs
      rw [emap_ok] at h; obtain ⟨s, hs', rfl⟩ := h
      refine ⟨.inl ⟨k, hn, hs'⟩, .inr ⟨?_, rfl⟩⟩
      intro e; rw [← hn, ← hsrv] at e; rw [Known.name_inj _ _ e] at hs; cases hs
    · rename_i hs
      split at h
      · rename_i hkl
        subst hkl
        rw [ebind_ok] at h
        obtain ⟨sv, hsv, h⟩ := h
        simp only [epure_ok] at h; subst h
        exact ⟨.inr ⟨rfl, notSetting_of _ _ hn rfl⟩, .inl ⟨hn.symm, sv, hsv, rfl⟩⟩
      · rename_i hkl
        rw [emap_ok] at h; obtain ⟨_, _, rfl⟩ := h
        refine ⟨.inr ⟨rfl, notSetting_of _ _ hn (bool_false_of_not _ hs)⟩, .inr ⟨?_, rfl⟩⟩
        intro e; rw [← hn, ← hsrv] at e; exact hkl (Known.name_inj _ _ e)

theorem httpStep_settings : SettingsStep httpStep (·.s) :=
  fun _ _ _ h => (httpStep_ok _ _ _ h).2.1

theorem mainStep_ok (st : MainSt) (d : Directive) (st' : MainSt) (h : mainStep st d = .ok st') :
    Accepted .main d ∧
    ((d.name = b!"http" ∧ st.http = false ∧ st'.http = true ∧ elabHttp d = .ok st'.cfg.http) ∨
     (d.name ≠ b!"http" ∧ st'.http = st.http ∧ st'.cfg.http = st.cfg.http)) ∧
    (d.name = b!"events" → ∃ wc, (blockBody d >>= foldBody eventsStep none) = .ok wc) := by
  obtain ⟨o, hc, h, hacc⟩ := step_classify _ _ _ _ h
  refine ⟨hacc, ?_⟩
  have hk := classify_ok _ _ _ hc
  have hhttp : Known.http.name = b!"http" := rfl
  have hev : Known.events.name = b!"events" := rfl
  cases o with
  | none =>
    simp only [epure_ok] at h; subst h
    have hn := hk.2.2 rfl
    refine ⟨.inr ⟨?_, rfl, rfl⟩, ?_⟩
    · intro e; rw [e, ← hhttp, Known.ofName_self] at hn; cases hn
    · intro e; rw [e, ← hev, Known.ofName_self] at hn; cases hn
  | some k =>
    obtain ⟨hn, _⟩ := hk.2.1 k rfl
    simp only at h
    split at h
    · rename_i hkh
      subst hkh
      refine ⟨.inl ⟨hn.symm, ?_⟩, ?_⟩
      · split at h
        · simp [ethrow_ok, ebind_ok, emap_ok] at h
        · rename_i hst
          rw [ebind_ok] at h
          obtain ⟨hc', hh, h⟩ := h
          simp only [epure_ok] at h; subst h
          exact ⟨by simpa using hst, rfl, hh⟩
      · intro e; rw [← hn] at e; cases Known.name_inj _ _ (e.trans hev.symm)
    · rename_i hkh
      rw [emap_ok] at h; obtain ⟨st2, hst2, rfl⟩ := h
      refine ⟨.inr ⟨?_, rfl, rfl⟩, ?_⟩
      · intro e; rw [← hn, ← hhttp] at e; exact hkh (Known.name_inj _ _ e)
      · intro e
        rw [← hn, ← hev] at e
        have := Known.name_inj _ _ e; subst this
        simp only [mainOwn] at hst2
        split at hst2
        · simp [ethrow_ok, ebind_ok, emap_ok] at hst2
        · rw [ebind_ok] at hst2
          obtain ⟨b, hb, hst2⟩ := hst2
          rw [ebind_ok] at hst2
          obtain ⟨wc, hwc, _⟩ := hst2
          exact ⟨wc, by rw [ebind_ok]; exact ⟨b, hb, hwc⟩⟩


/-! ## Folds -/

/-- The `auth_basic` value a block's text sets: from its (only) `auth_basic` directive. -/
def authOf (body : List Directive) : Option (Option Bytes) :=
  (body.find? (·.name == b!"auth_basic")).bind fun d => d.args.head?.map authArg

/-- An `add_header` entry the elaborator accepts. -/
def HeaderOk (e : Bytes × Bytes) : Prop :=
  isToken e.1 = true ∧ validValue e.2 = true ∧ lowerB e.1 ∉ framingHeaders

theorem orElse_none_left {α : Type} (o : Option α) : (none <|> o) = o := by cases o <;> rfl
theorem orElse_none_right {α : Type} (o : Option α) : (o <|> none) = o := by cases o <;> rfl
theorem orElse_some {α : Type} (a : α) (o : Option α) : (some a <|> o) = some a := rfl

theorem orElse3_some {α : Type} (a b c : Option α) (x : α) (h : (a <|> (b <|> c)) = some x) :
    a = some x ∨ (a = none ∧ b = some x) ∨ (a = none ∧ b = none ∧ c = some x) := by
  cases a <;> cases b <;> cases c <;> simp_all [orElse_none_left] <;> first | rfl | (cases h; rfl)

theorem mem_getD_orElse3 {α : Type} (a b c : Option (List α)) (e : α)
    (h : e ∈ (a <|> (b <|> c)).getD []) : e ∈ a.getD [] ∨ e ∈ b.getD [] ∨ e ∈ c.getD [] := by
  cases a <;> cases b <;> cases c <;> simp_all [orElse_none_left] <;> first | simp_all | skip

theorem authBasic_name : Known.authBasic.name = b!"auth_basic" := rfl

theorem fold_auth {σ : Type} (step : σ → Directive → Except String σ) (S : σ → Settings)
    (hs : SettingsStep step S) :
    ∀ (body : List Directive) (x x' : σ), foldBody step x body = .ok x' →
      (S x').authBasic = ((S x).authBasic <|> authOf body)
  | [], x, x', h => by
    simp [foldBody] at h; subst h; simp [authOf, orElse_none_right]
  | d :: ds, x, x', h => by
    obtain ⟨x1, h1, h2⟩ := (foldBody_cons step x d ds x').mp h
    have ih := fold_auth step S hs ds x1 x' h2
    rw [ih]
    by_cases hd : d.name = b!"auth_basic"
    · have hfind : authOf (d :: ds) = d.args.head?.map authArg := by
        simp [authOf, hd]
      rw [hfind]
      rcases hs x d x1 h1 with ⟨k, hn, hk⟩ | ⟨_, hns⟩
      · have : k = .authBasic := Known.name_inj _ _ (hn.trans (hd.trans authBasic_name.symm))
        subst this
        obtain ⟨a, ha, _, hnone, hx1⟩ := (elabSetting_auth_iff d (S x) (S x1)).mp hk
        rw [hx1, hnone, ha]; rfl
      · have := hns .authBasic (by rw [hd, ← authBasic_name, Known.ofName_self])
        cases this
    · have hfind : authOf (d :: ds) = authOf ds := by
        simp [authOf, hd]
      rw [hfind]
      rcases hs x d x1 h1 with ⟨k, hn, hk⟩ | ⟨he, _⟩
      · have hka : k ≠ .authBasic := by
          intro e; subst e; exact hd (hn.symm.trans authBasic_name)
        rw [elabSetting_authBasic k d _ _ hka hk]
      · rw [he]

theorem fold_headers {σ : Type} (step : σ → Directive → Except String σ) (S : σ → Settings)
    (hs : SettingsStep step S) (body : List Directive) (x x' : σ)
    (h0 : ∀ e ∈ (S x).addHeaders.getD [], HeaderOk e) (h : foldBody step x body = .ok x') :
    ∀ e ∈ (S x').addHeaders.getD [], HeaderOk e := by
  refine foldBody_inv step (fun y => ∀ e ∈ (S y).addHeaders.getD [], HeaderOk e) ?_ body x x' h0 h
  intro y d y' hy hstep
  rcases hs y d y' hstep with ⟨k, _, hk⟩ | ⟨he, _⟩
  · by_cases hka : k = .addHeader
    · subst hka
      obtain ⟨n, v, hnv, he⟩ := elabSetting_addHeader d _ _ hk
      rw [he]
      intro e hmem
      simp only [Option.getD_some, List.mem_append, List.mem_singleton] at hmem
      rcases hmem with hmem | rfl
      · exact hy e hmem
      · exact headerArgs_ok d n v hnv
    · rw [elabSetting_addHeaders k d _ _ hka hk]; exact hy
  · rw [he]; exact hy

theorem fold_errorPages {σ : Type} (step : σ → Directive → Except String σ) (S : σ → Settings)
    (hs : SettingsStep step S) (body : List Directive) (x x' : σ)
    (h0 : ∀ p ∈ (S x).errorPages.getD [], errorPageCodeOk p.1 = true) (h : foldBody step x body = .ok x') :
    ∀ p ∈ (S x').errorPages.getD [], errorPageCodeOk p.1 = true := by
  refine foldBody_inv step (fun y => ∀ p ∈ (S y).errorPages.getD [], errorPageCodeOk p.1 = true) ?_ body x x' h0 h
  intro y d y' hy hstep
  rcases hs y d y' hstep with ⟨k, _, hk⟩ | ⟨he, _⟩
  · by_cases hka : k = .errorPage
    · subst hka
      obtain ⟨ps, hps, he⟩ := elabSetting_errorPage d _ _ hk
      rw [he]
      intro p hmem
      simp only [Option.getD_some, List.mem_append] at hmem
      rcases hmem with hmem | hmem
      · exact hy p hmem
      · exact errorPageArgs_ok d ps hps p hmem
    · rw [elabSetting_errorPages k d _ _ hka hk]; exact hy
  · rw [he]; exact hy

/-! ## Blocks -/

theorem blockBody_ok (d : Directive) (b : List Directive) :
    blockBody d = .ok b ↔ d.args = [] ∧ d.block = some b := by
  unfold blockBody
  cases ha : d.args <;> cases hb : d.block <;> simp [eq_comm]

theorem elabLocation_ok (d : Directive) (l : Location) (h : elabLocation d = .ok l) :
    ∃ body, d.block = some body ∧ ∃ kind uri, locHead d.args = .ok (kind, uri) ∧
      foldBody (locStep kind.isRegex) { kind, uri } body = .ok l := by
  unfold elabLocation at h
  rw [ebind_ok] at h
  obtain ⟨⟨kind, uri⟩, hh, h⟩ := h
  simp only at h
  split at h
  · split at h
    · rename_i body hb
      rw [ebind_ok] at h
      obtain ⟨l1, hl1, h⟩ := h
      refine ⟨body, hb, kind, uri, hh, ?_⟩
      split at h <;> (try split at h) <;> (try split at h) <;> (try split at h) <;>
        simp_all [ethrow_ok, ebind_ok, epure_ok, emap_ok]
    · simp [ethrow_ok, ebind_ok, emap_ok] at h
  · simp [ethrow_ok, ebind_ok, emap_ok] at h


theorem elabLocation_auth (d : Directive) (l : Location) (h : elabLocation d = .ok l) :
    ∃ body, d.block = some body ∧ l.s.authBasic = authOf body := by
  obtain ⟨body, hb, kind, uri, _, hf⟩ := elabLocation_ok d l h
  refine ⟨body, hb, ?_⟩
  rw [fold_auth _ (·.s) (locStep_settings _) body _ l hf]
  exact orElse_none_left _

/-- Locations of a server, by their `location` directives. -/
def locDirs (body : List Directive) : List Directive := body.filter (·.name == b!"location")

/-- Servers of the http block, by their `server` directives. -/
def serverDirs (body : List Directive) : List Directive := body.filter (·.name == b!"server")

theorem serverFold_locs : ∀ (body : List Directive) (sv sv' : Server),
    foldBody serverStep sv body = .ok sv' →
    ∃ ls, Forall2 (fun d l => elabLocation d = .ok l) (locDirs body) ls ∧
      sv'.locations = sv.locations ++ ls
  | [], sv, sv', h => by
    simp [foldBody] at h; subst h; exact ⟨[], .nil, by simp [locDirs]⟩
  | d :: ds, sv, sv', h => by
    obtain ⟨sv1, h1, h2⟩ := (foldBody_cons serverStep sv d ds sv').mp h
    obtain ⟨ls, hls, he⟩ := serverFold_locs ds sv1 sv' h2
    rcases (serverStep_ok sv d sv1 h1).2.2 with ⟨hn, ha⟩ | ⟨hn, hl⟩
    · obtain ⟨l, hl, _, rfl⟩ := addLocation_ok _ _ _ ha
      refine ⟨l :: ls, ?_, ?_⟩
      · have : locDirs (d :: ds) = d :: locDirs ds := by simp [locDirs, hn]
        rw [this]; exact .cons hl hls
      · rw [he]; simp
    · refine ⟨ls, ?_, ?_⟩
      · have : locDirs (d :: ds) = locDirs ds := by simp [locDirs, hn]
        rw [this]; exact hls
      · rw [he, hl]

theorem serverFold_nodup (body : List Directive) (sv sv' : Server)
    (h0 : (sv.locations.filterMap locKey).Nodup) (h : foldBody serverStep sv body = .ok sv') :
    (sv'.locations.filterMap locKey).Nodup := by
  refine foldBody_inv serverStep (fun y => (y.locations.filterMap locKey).Nodup) ?_ body sv sv' h0 h
  intro y d y' hy hstep
  rcases (serverStep_ok y d y' hstep).2.2 with ⟨_, ha⟩ | ⟨_, hl⟩
  · obtain ⟨l, _, hfresh, rfl⟩ := addLocation_ok _ _ _ ha
    simp only [List.filterMap_append]
    cases hk : locKey l with
    | none => simpa [hk] using hy
    | some key =>
      simp only [List.filterMap_cons, hk, List.filterMap_nil]
      rw [List.nodup_append]
      refine ⟨hy, by simp, ?_⟩
      intro a ha b hb e
      simp only [List.mem_singleton] at hb
      subst hb; subst e
      obtain ⟨l', hl', hk'⟩ := List.mem_filterMap.mp ha
      exact hfresh (by simp [hk]) l' hl' (hk'.trans hk.symm)
  · rw [hl]; exact hy

theorem elabServer_ok (d : Directive) (sv : Server) (h : elabServer d = .ok sv) :
    ∃ body, d.args = [] ∧ d.block = some body ∧ ∃ sv0, foldBody serverStep {} body = .ok sv0 ∧
      sv.s = sv0.s ∧ sv.locations = sv0.locations := by
  unfold elabServer at h
  rw [ebind_ok] at h
  obtain ⟨body, hb, h⟩ := h
  obtain ⟨ha, hblk⟩ := (blockBody_ok d body).mp hb
  rw [ebind_ok] at h
  obtain ⟨sv0, hf, h⟩ := h
  rw [ebind_ok] at h
  obtain ⟨_, _, h⟩ := h
  rw [ebind_ok] at h
  obtain ⟨_, _, h⟩ := h
  rw [epure_ok] at h
  refine ⟨body, ha, hblk, sv0, hf, ?_⟩
  unfold withDefaultListen at h
  split at h <;> (subst h; exact ⟨rfl, rfl⟩)

/-- What an elaborated server is, up to its position `idx`. -/
def ServerOf (d : Directive) (sv : Server) : Prop :=
  ∃ sv0, elabServer d = .ok sv0 ∧ sv = { sv0 with idx := sv.idx }

theorem httpFold_servers : ∀ (body : List Directive) (h h' : HttpConf),
    foldBody httpStep h body = .ok h' →
    ∃ svs, Forall2 ServerOf (serverDirs body) svs ∧ h'.servers = h.servers ++ svs
  | [], h, h', hf => by
    simp [foldBody] at hf; subst hf; exact ⟨[], .nil, by simp [serverDirs]⟩
  | d :: ds, h, h', hf => by
    obtain ⟨h1, hs1, hs2⟩ := (foldBody_cons httpStep h d ds h').mp hf
    obtain ⟨svs, hsvs, he⟩ := httpFold_servers ds h1 h' hs2
    rcases (httpStep_ok h d h1 hs1).2.2 with ⟨hn, sv, hsv, hl⟩ | ⟨hn, hl⟩
    · refine ⟨{ sv with idx := h.servers.length } :: svs, ?_, ?_⟩
      · have : serverDirs (d :: ds) = d :: serverDirs ds := by simp [serverDirs, hn]
        rw [this]; exact .cons ⟨sv, hsv, rfl⟩ hsvs
      · rw [he, hl]; simp
    · refine ⟨svs, ?_, ?_⟩
      · have : serverDirs (d :: ds) = serverDirs ds := by simp [serverDirs, hn]
        rw [this]; exact hsvs
      · rw [he, hl]

theorem elabHttp_ok (d : Directive) (hc : HttpConf) (h : elabHttp d = .ok hc) :
    ∃ body, d.args = [] ∧ d.block = some body ∧ foldBody httpStep {} body = .ok hc := by
  unfold elabHttp at h
  rw [ebind_ok] at h
  obtain ⟨body, hb, h⟩ := h
  obtain ⟨ha, hblk⟩ := (blockBody_ok d body).mp hb
  rw [ebind_ok] at h
  obtain ⟨h1, hf, h⟩ := h
  rw [ebind_ok] at h
  obtain ⟨_, _, h⟩ := h
  rw [epure_ok] at h
  subst h
  exact ⟨body, ha, hblk, hf⟩

/-- An accepted `http` block names only declared zones (`checkLimitZones`). -/
theorem elabHttp_zones (d : Directive) (hc : HttpConf) (h : elabHttp d = .ok hc) :
    checkLimitZones hc = .ok () := by
  unfold elabHttp at h
  rw [ebind_ok] at h
  obtain ⟨body, _, h⟩ := h
  rw [ebind_ok] at h
  obtain ⟨h1, _, h⟩ := h
  rw [ebind_ok] at h
  obtain ⟨u, hu, h⟩ := h
  rw [epure_ok] at h
  subst h
  exact hu

/-- `http` directives of the main level. -/
def httpDirs (ds : List Directive) : List Directive := ds.filter (·.name == b!"http")

theorem mainFold_http : ∀ (ds : List Directive) (st st' : MainSt),
    foldBody mainStep st ds = .ok st' →
    (st'.http = st.http ∧ st'.cfg.http = st.cfg.http ∧ httpDirs ds = []) ∨
    (st.http = false ∧ st'.http = true ∧ ∃ d, httpDirs ds = [d] ∧ elabHttp d = .ok st'.cfg.http)
  | [], st, st', h => by
    simp [foldBody] at h; subst h; exact .inl ⟨rfl, rfl, rfl⟩
  | d :: ds, st, st', h => by
    obtain ⟨st1, h1, h2⟩ := (foldBody_cons mainStep st d ds st').mp h
    have ih := mainFold_http ds st1 st' h2
    rcases (mainStep_ok st d st1 h1).2.1 with ⟨hn, hf, ht, hh⟩ | ⟨hn, he, hc⟩
    · have hd : httpDirs (d :: ds) = d :: httpDirs ds := by simp [httpDirs, hn]
      rcases ih with ⟨e1, e2, e3⟩ | ⟨e1, _, _⟩
      · refine .inr ⟨hf, e1.trans ht, d, by rw [hd, e3], by rw [e2]; exact hh⟩
      · rw [ht] at e1; cases e1
    · have hd : httpDirs (d :: ds) = httpDirs ds := by simp [httpDirs, hn]
      rw [hd]
      rcases ih with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩
      · exact .inl ⟨e1.trans he, e2.trans hc, e3⟩
      · exact .inr ⟨he ▸ e1, e2, e3⟩

theorem elabConfig_ok (ds : List Directive) (cfg : Config) (w : List String)
    (h : elabConfig ds = .ok (cfg, w)) :
    ∃ st, foldBody mainStep {} ds = .ok st ∧ st.http = true ∧ cfg = st.cfg ∧
      w = configWarnings ds ++ shadowWarnings st.cfg.http ∧ sslConflict st.cfg.http.servers = none := by
  unfold elabConfig at h
  rw [ebind_ok] at h
  obtain ⟨st, hst, h⟩ := h
  cases hc : sslConflict st.cfg.http.servers with
  | some l =>
    simp only [hc] at h
    split at h <;> simp [ethrow_ok, ebind_ok, emap_ok] at h
  | none =>
    simp only [hc] at h
    split at h
    · simp [ethrow_ok, ebind_ok, emap_ok] at h
    · rename_i hh
      rw [ebind_ok] at h
      obtain ⟨_, _, h⟩ := h
      simp only [epure_ok, Prod.mk.injEq] at h
      exact ⟨st, hst, by simpa using hh, h.1.symm, h.2.symm, hc⟩

/-- An accepted configuration with zones has `worker_processes 1` (`limitWorkers`). -/
theorem elabConfig_limitWorkers (ds : List Directive) (cfg : Config) (w : List String)
    (h : elabConfig ds = .ok (cfg, w)) : limitWorkers cfg = .ok () := by
  unfold elabConfig at h
  rw [ebind_ok] at h
  obtain ⟨st, hst, h⟩ := h
  cases hc : sslConflict st.cfg.http.servers with
  | some l =>
    simp only [hc] at h
    split at h <;> simp [ethrow_ok, ebind_ok, emap_ok] at h
  | none =>
    simp only [hc] at h
    split at h
    · simp [ethrow_ok, ebind_ok, emap_ok] at h
    · rw [ebind_ok] at h
      obtain ⟨u, hu, h⟩ := h
      simp only [epure_ok, Prod.mk.injEq] at h
      rw [← h.1]; exact hu


theorem Forall2.mem_right {α β : Type} {R : α → β → Prop} :
    ∀ {as bs}, Forall2 R as bs → ∀ b ∈ bs, ∃ a ∈ as, R a b
  | _, _, .nil, b, hb => by simp at hb
  | _, _, .cons r t, b, hb => by
    cases List.mem_cons.mp hb with
    | inl e => exact ⟨_, List.mem_cons_self, e ▸ r⟩
    | inr e =>
      obtain ⟨a, ha, hr⟩ := Forall2.mem_right t b e
      exact ⟨a, List.mem_cons_of_mem _ ha, hr⟩

theorem eventsStep_accepted (wc : Option Nat) (e : Directive) (wc' : Option Nat)
    (h : eventsStep wc e = .ok wc') : Accepted .events e := by
  obtain ⟨_, _, _, h⟩ := step_classify _ _ _ _ h
  exact h

theorem mem_locDirs (body : List Directive) (d : Directive) :
    d ∈ locDirs body ↔ d ∈ body ∧ d.name = b!"location" := by
  simp [locDirs]

theorem mem_serverDirs (body : List Directive) (d : Directive) :
    d ∈ serverDirs body ↔ d ∈ body ∧ d.name = b!"server" := by
  simp [serverDirs]

theorem elabLocation_closed (d : Directive) (l : Location) (h : elabLocation d = .ok l) :
    ∃ body, d.block = some body ∧ ∀ c ∈ body, Accepted .location c := by
  obtain ⟨body, hb, kind, uri, _, hf⟩ := elabLocation_ok d l h
  refine ⟨body, hb, fun c hc => ?_⟩
  obtain ⟨t, t', ht⟩ := foldBody_each _ body _ _ hf c hc
  exact (locStep_ok _ _ _ _ ht).1

theorem serverBody_closed (body : List Directive) (sv sv' : Server)
    (h : foldBody serverStep sv body = .ok sv') :
    ∀ c ∈ body, Accepted .server c ∧ (c.name = b!"location" → ∃ l, elabLocation c = .ok l) := by
  intro c hc
  obtain ⟨t, t', ht⟩ := foldBody_each _ body _ _ h c hc
  have := serverStep_ok _ _ _ ht
  refine ⟨this.1, fun hn => ?_⟩
  rcases this.2.2 with ⟨_, ha⟩ | ⟨hn', _⟩
  · obtain ⟨l, hl, _⟩ := addLocation_ok _ _ _ ha; exact ⟨l, hl⟩
  · exact absurd hn hn'

theorem httpBody_closed (body : List Directive) (hc hc' : HttpConf)
    (h : foldBody httpStep hc body = .ok hc') :
    ∀ c ∈ body, Accepted .http c ∧ (c.name = b!"server" → ∃ sv, elabServer c = .ok sv) := by
  intro c hmem
  obtain ⟨t, t', ht⟩ := foldBody_each _ body _ _ h c hmem
  have := httpStep_ok _ _ _ ht
  refine ⟨this.1, fun hn => ?_⟩
  rcases this.2.2 with ⟨_, sv, hsv, _⟩ | ⟨hn', _⟩
  · exact ⟨sv, hsv⟩
  · exact absurd hn hn'


/-! ## `return`: the first one wins -/

/-- The `return` a block's text sets: its first `return` directive. -/
def retOf (body : List Directive) : Option (Nat × Option Bytes) :=
  (body.find? (·.name == b!"return")).bind fun d => (parseReturn d.args).toOption

theorem orElse_some_assoc {α : Type} (a : Option α) (r : α) (b : Option α) :
    ((a <|> some r) <|> b) = (a <|> some r) := by
  cases a <;> rfl

theorem ret_name : Known.ret.name = b!"return" := rfl

theorem locOwn_ret (r : Bool) (k : Known) (d : Directive) (l l' : Location)
    (h : locOwn r k d l = .ok l') :
    (k = .ret → ∃ x, parseReturn d.args = .ok x ∧ l'.ret = (l.ret <|> some x)) ∧
    (k ≠ .ret → l'.ret = l.ret) := by
  constructor
  · rintro rfl
    simp only [locOwn, ebind_ok, epure_ok] at h
    obtain ⟨_, _, x, hx, rfl⟩ := h
    exact ⟨x, hx, rfl⟩
  · intro hk
    revert h
    cases k <;> simp [locOwn, notAllowed, ebind_ok, emap_ok, epure_ok, setOnce_ok, ethrow_ok,
      -Bool.exists_bool] at hk ⊢
    all_goals (repeat' constructor) <;> intros <;> subst_vars <;> try rfl
    all_goals (rename_i hh; split at hh <;> (try split at hh) <;>
      (try simp [ethrow_ok, ebind_ok, epure_ok, emap_ok, setOnce_ok] at hh))
    all_goals (try (obtain ⟨_, _, hh⟩ := hh; subst hh; rfl))

theorem locStep_ret (r : Bool) (l : Location) (d : Directive) (l' : Location)
    (h : locStep r l d = .ok l') :
    (d.name = b!"return" → ∃ x, parseReturn d.args = .ok x ∧ l'.ret = (l.ret <|> some x)) ∧
    (d.name ≠ b!"return" → l'.ret = l.ret) := by
  obtain ⟨o, hc, h, _⟩ := step_classify _ _ _ _ h
  have hk := classify_ok _ _ _ hc
  cases o with
  | none =>
    simp only [epure_ok] at h; subst h
    refine ⟨fun hn => ?_, fun _ => rfl⟩
    have := hk.2.2 rfl
    rw [hn, ← ret_name, Known.ofName_self] at this; cases this
  | some k =>
    obtain ⟨hn, _⟩ := hk.2.1 k rfl
    simp only at h
    split at h
    · rename_i hs
      rw [emap_ok] at h; obtain ⟨s, _, rfl⟩ := h
      refine ⟨fun e => ?_, fun _ => rfl⟩
      rw [← hn, ← ret_name] at e; rw [Known.name_inj _ _ e] at hs; cases hs
    · rw [emap_ok] at h; obtain ⟨l2, h2, rfl⟩ := h
      have := locOwn_ret r k d l l2 h2
      refine ⟨fun e => this.1 ?_, fun e => this.2 ?_⟩
      · rw [← hn, ← ret_name] at e; exact Known.name_inj _ _ e
      · intro hk'; subst hk'; exact e hn.symm

/-- In a location, the first `return` wins (later ones are checked, not used). -/
theorem locFold_ret (r : Bool) :
    ∀ (body : List Directive) (l l' : Location), foldBody (locStep r) l body = .ok l' →
      l'.ret = (l.ret <|> retOf body)
  | [], l, l', h => by simp [foldBody] at h; subst h; simp [retOf, orElse_none_right]
  | d :: ds, l, l', h => by
    obtain ⟨l1, h1, h2⟩ := (foldBody_cons _ l d ds l').mp h
    rw [locFold_ret r ds l1 l' h2]
    have hst := locStep_ret r l d l1 h1
    by_cases hd : d.name = b!"return"
    · obtain ⟨x, hx, he⟩ := hst.1 hd
      have : retOf (d :: ds) = some x := by simp [retOf, hd, hx, Except.toOption]
      rw [this, he, orElse_some_assoc]
    · have : retOf (d :: ds) = retOf ds := by simp [retOf, hd]
      rw [this, hst.2 hd]

theorem serverOwn_ret (k : Known) (d : Directive) (sv sv' : Server)
    (h : serverOwn k d sv = .ok sv') :
    (k = .ret → ∃ x, parseReturn d.args = .ok x ∧ sv'.ret = (sv.ret <|> some x)) ∧
    (k ≠ .ret → sv'.ret = sv.ret) := by
  constructor
  · rintro rfl
    simp only [serverOwn, ebind_ok, epure_ok] at h
    obtain ⟨_, _, x, hx, rfl⟩ := h
    exact ⟨x, hx, rfl⟩
  · intro hk
    revert h
    cases k <;> simp [serverOwn, notAllowed, ebind_ok, emap_ok, epure_ok, setOnce_ok, ethrow_ok,
      -Bool.exists_bool] at hk ⊢
    all_goals (repeat' constructor) <;> intros <;> subst_vars <;> try rfl
    all_goals (rename_i hh; split at hh <;> (try split at hh) <;> simp [ethrow_ok, ebind_ok, epure_ok, emap_ok] at hh)
    all_goals (subst hh; rfl)


theorem serverStep_ret (sv : Server) (d : Directive) (sv' : Server)
    (h : serverStep sv d = .ok sv') :
    (d.name = b!"return" → ∃ x, parseReturn d.args = .ok x ∧ sv'.ret = (sv.ret <|> some x)) ∧
    (d.name ≠ b!"return" → sv'.ret = sv.ret) := by
  obtain ⟨o, hc, h, _⟩ := step_classify _ _ _ _ h
  have hk := classify_ok _ _ _ hc
  cases o with
  | none =>
    simp only [epure_ok] at h; subst h
    refine ⟨fun hn => ?_, fun _ => rfl⟩
    have := hk.2.2 rfl
    rw [hn, ← ret_name, Known.ofName_self] at this; cases this
  | some k =>
    obtain ⟨hn, _⟩ := hk.2.1 k rfl
    simp only at h
    have hne : k ≠ .ret → d.name ≠ b!"return" := by
      intro hk' e; rw [← hn, ← ret_name] at e; exact hk' (Known.name_inj _ _ e)
    split at h
    · rename_i hs
      rw [emap_ok] at h; obtain ⟨s, _, rfl⟩ := h
      exact ⟨fun e => absurd e (hne (by intro hr; subst hr; cases hs)), fun _ => rfl⟩
    · split at h
      · rename_i hl
        subst hl
        obtain ⟨l, _, _, rfl⟩ := addLocation_ok _ _ _ h
        exact ⟨fun e => absurd e (hne (by intro hr; cases hr)), fun _ => rfl⟩
      · rw [emap_ok] at h; obtain ⟨sv2, h2, rfl⟩ := h
        have := serverOwn_ret k d sv sv2 h2
        refine ⟨fun e => this.1 ?_, fun e => this.2 ?_⟩
        · rw [← hn, ← ret_name] at e; exact Known.name_inj _ _ e
        · intro hk'; subst hk'; exact e hn.symm

/-- In a server, the first `return` wins. -/
theorem serverFold_ret :
    ∀ (body : List Directive) (sv sv' : Server), foldBody serverStep sv body = .ok sv' →
      sv'.ret = (sv.ret <|> retOf body)
  | [], sv, sv', h => by simp [foldBody] at h; subst h; simp [retOf, orElse_none_right]
  | d :: ds, sv, sv', h => by
    obtain ⟨sv1, h1, h2⟩ := (foldBody_cons _ sv d ds sv').mp h
    rw [serverFold_ret ds sv1 sv' h2]
    have hst := serverStep_ret sv d sv1 h1
    by_cases hd : d.name = b!"return"
    · obtain ⟨x, hx, he⟩ := hst.1 hd
      have : retOf (d :: ds) = some x := by simp [retOf, hd, hx, Except.toOption]
      rw [this, he, orElse_some_assoc]
    · have : retOf (d :: ds) = retOf ds := by simp [retOf, hd]
      rw [this, hst.2 hd]

theorem elabServer_ret (d : Directive) (sv : Server) (h : elabServer d = .ok sv) :
    ∃ body, d.block = some body ∧ sv.ret = retOf body := by
  unfold elabServer at h
  rw [ebind_ok] at h
  obtain ⟨body, hb, h⟩ := h
  obtain ⟨_, hblk⟩ := (blockBody_ok d body).mp hb
  rw [ebind_ok] at h
  obtain ⟨sv0, hf, h⟩ := h
  rw [ebind_ok] at h
  obtain ⟨_, _, h⟩ := h
  rw [ebind_ok] at h
  obtain ⟨_, _, h⟩ := h
  rw [epure_ok] at h
  refine ⟨body, hblk, ?_⟩
  have := serverFold_ret body {} sv0 hf
  unfold withDefaultListen at h
  split at h <;> (subst h; rw [this]; exact orElse_none_left _)

/-! ## Lexer and parser round trip -/

/-- Escape a word for a double-quoted string: `"` and `\` get a backslash. -/
def escQ (w : Bytes) : Bytes := w.flatMap fun c => if c == 34 || c == 92 then [92, c] else [c]

theorem takeQuoted_escQ (rest : Bytes) : ∀ w : Bytes, takeQuoted 34 (escQ w ++ 34 :: rest) = some (w, rest)
  | [] => by simp [escQ, takeQuoted]
  | c :: w => by
    by_cases hc : c = 34 ∨ c = 92
    · have h1 : escQ (c :: w) ++ 34 :: rest = 92 :: c :: (escQ w ++ 34 :: rest) := by
        simp [escQ, hc]
      rw [h1, takeQuoted, takeQuoted_escQ rest w]
      rcases hc with rfl | rfl <;> rfl
    · have h1 : escQ (c :: w) ++ 34 :: rest = c :: (escQ w ++ 34 :: rest) := by
        simp [escQ, hc]
      rw [h1]
      have h92 : c ≠ 92 := fun e => hc (.inr e)
      have h34 : c ≠ 34 := fun e => hc (.inl e)
      unfold takeQuoted
      split
      · rename_i heq; simp at heq
      · rename_i heq; simp at heq; exact absurd heq.1 h92
      · rename_i heq; simp at heq; obtain ⟨rfl, rfl⟩ := heq
        simp [h34, takeQuoted_escQ rest w]

/-- A token as text: words always quoted. -/
def renderTok : Tok → Bytes
  | .word w => 34 :: (escQ w ++ [34])
  | .semi => [59]
  | .lbrace => [123]
  | .rbrace => [125]

/-- Tokens as text, each followed by a space. -/
def renderToks : List Tok → Bytes
  | [] => []
  | t :: ts => renderTok t ++ 32 :: renderToks ts

theorem renderToks_length : ∀ ts : List Tok, 2 * ts.length ≤ (renderToks ts).length
  | [] => by simp [renderToks]
  | t :: ts => by
    have ih := renderToks_length ts
    have : 1 ≤ (renderTok t).length := by cases t <;> simp [renderTok]
    simp only [renderToks, List.length_append, List.length_cons]
    omega

theorem lexAux_space (n : Nat) (r : Bytes) : lexAux (n + 1) (32 :: r) = lexAux n r := by
  simp [lexAux, isSpaceB]

theorem lexAux_renderToks : ∀ (ts : List Tok) (n : Nat), 2 * ts.length ≤ n →
    lexAux (n + 1) (renderToks ts) = .ok ts
  | [], n, _ => by simp [renderToks, lexAux]
  | t :: ts, n, hn => by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by simp at hn; omega⟩
    have ih := lexAux_renderToks ts m (by simp at hn; omega)
    cases t with
    | word w =>
      simp only [renderToks, renderTok, List.cons_append, List.append_assoc]
      rw [show m + 2 + 1 = (m + 2) + 1 from rfl, lexAux]
      simp [isSpaceB, takeQuoted_escQ, lexAux_space, ih]; rfl
    | semi => simp [renderToks, renderTok, lexAux, isSpaceB, ih]; rfl
    | lbrace => simp [renderToks, renderTok, lexAux, isSpaceB, ih]; rfl
    | rbrace => simp [renderToks, renderTok, lexAux, isSpaceB, ih]; rfl

/-- **Lexer round trip**: rendering tokens (words quoted and escaped) and lexing gives them back. -/
theorem lex_renderToks (ts : List Tok) : lex (renderToks ts) = .ok ts :=
  lexAux_renderToks ts _ (renderToks_length ts)

mutual
/-- The tokens of a directive: name and arguments as words, then `;` or a block. -/
def dirToks : Directive → List Tok
  | .mk n a none => .word n :: (a.map .word ++ [.semi])
  | .mk n a (some b) => .word n :: (a.map .word ++ .lbrace :: (dirsToks b ++ [.rbrace]))
def dirsToks : List Directive → List Tok
  | [] => []
  | d :: ds => dirToks d ++ dirsToks ds
end

theorem takeArgs_words (a : List Bytes) (t : Tok) (x : List Tok) (ht : ∀ w, t ≠ .word w) :
    takeArgs (a.map .word ++ t :: x) = (a, t :: x) := by
  induction a with
  | nil => cases t <;> simp_all [takeArgs]
  | cons w a ih => simp [takeArgs, ih]

theorem parseBlock_dirsToks : ∀ (fuel : Nat) (ds : List Directive), (dirsToks ds).length < fuel →
    (∀ rest, parseBlock fuel false (dirsToks ds ++ .rbrace :: rest) = .ok (ds, rest)) ∧
    parseBlock fuel true (dirsToks ds) = .ok (ds, [])
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | fuel + 1, [], _ => by simp [dirsToks, parseBlock]
  | fuel + 1, d :: ds, h => by
    obtain ⟨n, a, b⟩ := d
    cases b with
    | none =>
      have hl : (dirsToks ds).length < fuel := by
        simp [dirsToks, dirToks] at h; omega
      have ih := parseBlock_dirsToks fuel ds hl
      constructor
      · intro rest
        simp only [dirsToks, dirToks, List.cons_append, List.append_assoc]
        rw [parseBlock]
        simp only [takeArgs_words a .semi _ (by simp), List.nil_append, ih.1 rest]
        rfl
      · simp only [dirsToks, dirToks, List.cons_append, List.append_assoc]
        rw [parseBlock]
        simp only [takeArgs_words a .semi _ (by simp), List.nil_append, ih.2]
        rfl
    | some b =>
      have hl : (dirsToks ds).length < fuel := by
        simp [dirsToks, dirToks] at h; omega
      have hb : (dirsToks b).length < fuel := by
        simp [dirsToks, dirToks] at h; omega
      have ih := parseBlock_dirsToks fuel ds hl
      have ihb := parseBlock_dirsToks fuel b hb
      constructor
      · intro rest
        simp only [dirsToks, dirToks, List.cons_append, List.append_assoc]
        rw [parseBlock]
        simp only [takeArgs_words a .lbrace _ (by simp), List.nil_append, ihb.1]
        simp only [bind, Except.bind, ih.1 rest]; rfl
      · simp only [dirsToks, dirToks, List.cons_append, List.append_assoc]
        rw [parseBlock]
        simp only [takeArgs_words a .lbrace _ (by simp), List.nil_append, ihb.1]
        simp only [bind, Except.bind, ih.2]; rfl

/-- A configuration as text: every word quoted. -/
def renderConf (ds : List Directive) : Bytes := renderToks (dirsToks ds)

/-- **Parser round trip**: every directive tree, rendered as text, parses back to itself. -/
theorem parseDirectives_render (ds : List Directive) : parseDirectives (renderConf ds) = .ok ds := by
  simp only [parseDirectives, renderConf, lex_renderToks]
  show (parseBlock ((dirsToks ds).length + 1) true (dirsToks ds) >>= _) = _
  rw [(parseBlock_dirsToks _ ds (Nat.lt_succ_self _)).2]
  rfl

end LeanNginx.Proofs
