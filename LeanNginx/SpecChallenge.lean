import LeanNginx.SpecRfc4
import LeanNginx.SpecConfig
import LeanNginx.SpecVhost
import LeanNginx.Proofs.Loop
/-!
# Every 401 carries a challenge (RFC 9110 §11.6.1, §15.5.2)

RFC 9110 §11.6.1: "A server generating a 401 (Unauthorized) response MUST send a
WWW-Authenticate header field containing at least one challenge." R72 shows that no source of the
server's own answers other than `auth_basic` can be 401 in an accepted configuration; here the
whole serving loop is followed: every answer `serveRequest` gives with status 401 — an in-memory
error, an `error_page` file or a directory listing answering a 401, after any number of internal
redirects — carries `WWW-Authenticate: Basic realm="…"`.

The conditions are what the shell gives the loop: the configuration's `return`s are not 401
(true of every accepted configuration, `elabConfig_no_return_401`, and of the servers a connection
sees, `atLocal_retFree`), and the limiter's gates do not refuse with 401 (the gates carry the
location's `limit_req_status`/`limit_conn_status`, R55–R60, R67, which `nginx -t` refuses at 401,
R72). A 401 relayed from an upstream is the upstream's (R31) and is not the server's own answer.
-/

namespace LeanNginx

/-- A `WWW-Authenticate` field with a `Basic` challenge (RFC 7617 §2) among the fields `ex`. -/
def HasChallenge (ex : List (Bytes × Bytes)) : Prop :=
  ∃ realm, (b!"WWW-Authenticate", b!"Basic realm=\"" ++ realmQuoted realm ++ b!"\"") ∈ ex

/-- A final answer whose status is 401 carries a challenge: an in-memory answer or a listing with
status 401, and an `error_page` file answering a 401. -/
def Final.Challenged : Final → Prop
  | .simple code _ _ ex => code = 401 → HasChallenge ex
  | .file _ _ _ _ err => ∀ ex, err = some (401, ex) → HasChallenge ex
  | .listing _ _ code ex => code = 401 → HasChallenge ex
  | _ => True

/-- A server none of whose `return`s (its own and its locations') answers 401. -/
def RetFree (sv : Server) : Prop :=
  (∀ r, sv.ret = some r → r.1 ≠ 401) ∧ ∀ l ∈ sv.locations, ∀ r, l.ret = some r → r.1 ≠ 401

end LeanNginx

namespace LeanNginx.Spec
open LeanNginx LeanNginx.Proofs

/-- An action whose status, if it has one, is not 401. -/
def Coded401Free : Action → Prop
  | .error code => code ≠ 401
  | .text code _ => code ≠ 401
  | .redirect code _ => code ≠ 401
  | _ => True

/-- What a hop under settings `eff` may answer: no 401, or a 401 error when `auth_basic` is on. -/
def ActOk (eff : Settings) (a : Action) : Prop :=
  Coded401Free a ∨ (a = .error 401 ∧ ∃ realm, eff.authBasic = some (some realm))

/-- Every action a stat program can end in has property `P`. -/
def stepAll (P : Action → Prop) : Step → Prop
  | .done a => P a
  | .stat _ k => ∀ r, stepAll P (k r)

theorem stepAll_run {P : Action → Prop} (o : Bytes → Option Kind) :
    ∀ s : Step, stepAll P s → P (s.run o)
  | .done _, h => h
  | .stat p k, h => stepAll_run o (k (o p)) (h (o p))

theorem stepAll_mono {P Q : Action → Prop} (hpq : ∀ a, P a → Q a) :
    ∀ s : Step, stepAll P s → stepAll Q s
  | .done a, h => hpq a h
  | .stat _ k, h => fun r => stepAll_mono hpq (k r) (h r)

theorem absIndex_free (idx : Bytes) : stepAll Coded401Free (absIndex idx) := by
  unfold absIndex
  split <;> simp [stepAll, Coded401Free]

theorem serveDir_free (eff : Settings) (np : NPath) (base : Bytes) (segs : List Bytes) :
    ∀ idxs, stepAll Coded401Free (serveDir eff np base segs idxs)
  | [] => by
    simp only [serveDir, stepAll]
    intro r
    split
    · split <;> simp [stepAll, Coded401Free]
    · simp [stepAll, Coded401Free]
  | idx :: rest => by
    simp only [serveDir]
    split
    · simp only [stepAll]
      intro r
      split
      · simp [stepAll, Coded401Free]
      · simp only [stepAll]
        intro r2
        split
        · exact serveDir_free eff np base segs rest
        · simp [stepAll, Coded401Free]
    · split
      · exact absIndex_free idx
      · exact serveDir_free eff np base segs rest

theorem serveStatic_free (l : Location) (eff : Settings) (np : NPath) (query : Option Bytes) :
    stepAll Coded401Free (serveStatic l eff np query) := by
  unfold serveStatic
  split
  · simp [stepAll, Coded401Free]
  · split
    · exact serveDir_free _ _ _ _ _
    · simp only [stepAll]
      intro r
      split <;> simp [stepAll, Coded401Free]

theorem tryFiles_free (l : Location) (eff : Settings) (v : Vars) (query : Option Bytes)
    (own guarded : NPath → Bool) :
    ∀ items, stepAll Coded401Free (tryFiles l eff v query own guarded items)
  | [] => by simp [tryFiles, stepAll, Coded401Free]
  | [last] => by
    simp only [tryFiles]
    split
    · simp only [stepAll, Coded401Free]
      exact tryFilesCode_ne_401 _
    · split <;> simp [stepAll, Coded401Free]
  | item :: item2 :: rest => by
    simp only [tryFiles]
    split
    · exact tryFiles_free l eff v query own guarded (item2 :: rest)
    · split
      · exact tryFiles_free l eff v query own guarded (item2 :: rest)
      · split
        · simp [stepAll, Coded401Free]
        · simp only [stepAll]
          intro r
          split
          · split
            · exact tryFiles_free l eff v query own guarded (item2 :: rest)
            · split <;> simp [stepAll, Coded401Free]
          · split
            · split
              · exact serveDir_free _ _ _ _ _
              · simp [stepAll, Coded401Free]
            · exact tryFiles_free l eff v query own guarded (item2 :: rest)
          · exact tryFiles_free l eff v query own guarded (item2 :: rest)

theorem retAction_free (v : Vars) (c : Nat) (t : Option Bytes) (h : c ≠ 401) :
    Coded401Free (retAction v (c, t)) := by
  by_cases h4 : c = 444
  · subst h4
    simp [retAction, Coded401Free]
  · cases t with
    | none => simp [retAction, Coded401Free, h]
    | some t =>
      simp only [retAction]
      split <;> simp [Coded401Free, h]

theorem proxyTo_free (up : Upstream) (p : Bytes) (q : Option Bytes) :
    Coded401Free (proxyTo up p q) := by
  unfold proxyTo
  split
  · split <;> simp [Coded401Free]
  · simp [Coded401Free]

/-- **`route` never answers 401** when no `return` of the server or of the chosen location
does: its other statuses are fixed (404, 403, 405, 501, 400, 500, 301) or `try_files … =code`,
which is never 401 (`tryFilesCode_ne_401`). -/
theorem route_free (h : HttpConf) (sv : Server) (req : Request) (v : Vars) (np : NPath)
    (hsv : ∀ r, sv.ret = some r → r.1 ≠ 401)
    (hl : ∀ r, ((selectLocation sv.locations np.uri).getD defaultLocation).ret = some r → r.1 ≠ 401) :
    stepAll Coded401Free (route h sv req v np) := by
  unfold route
  cases hs : sv.ret with
  | some r => exact retAction_free v r.1 r.2 (hsv r hs)
  | none =>
    simp only []
    generalize (selectLocation sv.locations np.uri).getD defaultLocation = L at hl ⊢
    cases hr : L.ret with
    | some r => exact retAction_free v r.1 r.2 (hl r hr)
    | none =>
      cases hp : L.proxy with
      | some up =>
        simp only []
        split
        · simp [stepAll, Coded401Free]
        · split
          · simp [stepAll, Coded401Free]
          · exact proxyTo_free _ _ _
      | none =>
        simp only []
        split
        · simp only [stepAll, Coded401Free]
          split <;> decide
        · split
          · exact tryFiles_free _ _ _ _ _ _ _
          · exact serveStatic_free _ _ _ _

theorem authDenied_on {eff : Settings} {users : Bytes → List (Bytes × Bytes)} {authz : Option Bytes}
    (h : authDenied eff users authz = true) : ∃ realm, eff.authBasic = some (some realm) := by
  unfold authDenied at h
  split at h
  · exact ⟨_, by assumption⟩
  · simp at h

/-- A hop's routing (`routeAuth`) answers 401 only when `auth_basic` is on for the hop's location. -/
theorem routeAuth_act (h : HttpConf) (sv : Server) (req : Request) (v : Vars) (np : NPath)
    (users : Bytes → List (Bytes × Bytes)) (authz : Option Bytes)
    (hsv : ∀ r, sv.ret = some r → r.1 ≠ 401)
    (hl : ∀ r, ((selectLocation sv.locations np.uri).getD defaultLocation).ret = some r → r.1 ≠ 401) :
    stepAll (ActOk (effective h sv ((selectLocation sv.locations np.uri).getD defaultLocation)))
      (routeAuth h sv req v np users authz) := by
  dsimp only [routeAuth]
  split
  · exact .inl (by simp [Coded401Free])
  · split
    · rename_i hd
      simp only [Bool.and_eq_true] at hd
      exact .inr ⟨rfl, authDenied_on hd.2⟩
    · exact stepAll_mono (fun a ha => .inl ha) _ (route_free h sv req v np hsv hl)

theorem orElse_some_cases {a b : Option Nat} {c : Nat} (h : (a <|> b) = some c) :
    a = some c ∨ b = some c := by
  cases a with
  | none => exact .inr h
  | some x => exact .inl h

theorem gate_code_ne {g : Gate} (hg : g ≠ .refused 401) {c : Nat} (hc : g.code = some c) : c ≠ 401 := by
  cases g with
  | pending => simp [Gate.code] at hc
  | passed => simp [Gate.code] at hc
  | refused k =>
    simp only [Gate.code, Option.some.injEq] at hc
    subst hc
    intro e
    subst e
    exact hg rfl

theorem refusedAt_ne (g : Gates) (h1 : g.req ≠ .refused 401) (h2 : g.conn ≠ .refused 401)
    (n c : Nat) (h : g.refusedAt n = some c) : c ≠ 401 := by
  unfold Gates.refusedAt at h
  rcases orElse_some_cases h with h | h
  · split at h
    · exact gate_code_ne h1 h
    · cases h
  · split at h
    · exact gate_code_ne h2 h
    · cases h

theorem loc_retFree (sv : Server) (hsv : RetFree sv) (uri : Bytes) :
    ∀ r, ((selectLocation sv.locations uri).getD defaultLocation).ret = some r → r.1 ≠ 401 := by
  intro r hr
  cases hs : selectLocation sv.locations uri with
  | none => rw [hs] at hr; simp [defaultLocation] at hr
  | some l =>
    rw [hs] at hr
    exact hsv.2 l (selectLocation_sound _ _ _ hs).1 r hr

/-- A hop (`hopAt`: the limiter's refusal, else `routeAuth`) answers 401 only when `auth_basic` is
on for the hop's location. -/
theorem hopAt_act (c : ServeCtx) (np : NPath) (q : Option Bytes) (m : Bytes) (n : Nat)
    (o : Bytes → Option Kind) (hg : c.v0.gates.req ≠ .refused 401 ∧ c.v0.gates.conn ≠ .refused 401)
    (hsv : RetFree c.sv) : ActOk (c.eff np) ((c.hopAt np q m n).run o) := by
  unfold ServeCtx.hopAt
  split
  · rename_i code hcode
    refine .inl ?_
    simp only [Step.run, Coded401Free]
    unfold ServeCtx.gate gateAt at hcode
    split at hcode
    · rename_i k hk
      simp only [GateAt.refuse.injEq] at hcode
      subst hcode
      exact refusedAt_ne _ hg.1 hg.2 _ _ hk
    · split at hcode <;> cases hcode
  · exact stepAll_run o _ (routeAuth_act _ _ _ _ np _ _ hsv.1 (loc_retFree c.sv hsv np.uri))

/-- What a pending error carries: a 401's fields have a challenge. -/
def ErrOk (e : Option (Nat × List (Bytes × Bytes))) : Prop :=
  ∀ ex, e = some (401, ex) → HasChallenge ex

theorem challenge_of (eff : Settings) (code : Nat) (l : List (Bytes × Bytes))
    (hact : ActOk eff (.error code)) (hc : code = 401) : HasChallenge (errorExtraHeaders eff code ++ l) := by
  subst hc
  rcases hact with h | ⟨-, realm, hr⟩
  · exact absurd rfl h
  · exact ⟨realm, by simp [errorExtraHeaders, authChallenge, hr]⟩

theorem hopOf_challenged (c : ServeCtx) (np : NPath) (q : Option Bytes) (m : Bytes)
    (e : Option (Nat × List (Bytes × Bytes))) (a : Action) (f : Final)
    (hi : ErrOk e) (hact : ActOk (c.eff np) a) (h : hopOf c np q m e a = .final f) : f.Challenged := by
  cases a with
  | internal n qq => simp [hopOf] at h
  | error code =>
    simp only [hopOf] at h
    split at h
    · split at h
      · simp only [Hop.final.injEq] at h; subst h; simp [Final.Challenged]
      · split at h
        · simp at h
        · simp only [Hop.final.injEq] at h; subst h
          simp only [Final.Challenged, errorFinal]
          exact challenge_of _ code _ hact
    · rename_i orig ex _ _
      simp only [Hop.final.injEq] at h; subst h
      simp only [Final.Challenged, errorFinal]
      intro hc; subst hc; exact hi _ rfl
    · simp only [Hop.final.injEq] at h; subst h
      simp only [Final.Challenged, errorFinal]
      exact challenge_of _ code _ hact
  | autoindex d =>
    simp only [hopOf] at h
    split at h
    · simp only [Hop.final.injEq] at h; subst h; simp [Final.Challenged]
    · simp only [Hop.final.injEq] at h; subst h
      simp only [Final.Challenged]
      intro hc; subst hc; first | exact hi _ rfl | (rename_i he; exact hi _ he)
  | file p s t =>
    simp only [hopOf, Hop.final.injEq] at h; subst h
    simp only [Final.Challenged]; exact hi
  | redirect cd l =>
    simp only [hopOf, Hop.final.injEq] at h; subst h
    simp only [Final.Challenged]
    intro hc
    rcases hact with h' | ⟨h', -⟩
    · exact absurd hc h'
    · cases h'
  | text cd t =>
    simp only [hopOf, Hop.final.injEq] at h; subst h
    simp only [Final.Challenged]
    intro hc
    rcases hact with h' | ⟨h', -⟩
    · exact absurd hc h'
    · cases h'
  | close => simp only [hopOf, Hop.final.injEq] at h; subst h; trivial
  | proxy up t => simp only [hopOf, Hop.final.injEq] at h; subst h; trivial

theorem hopOf_again_challenged (c : ServeCtx) (np : NPath) (q : Option Bytes) (m : Bytes)
    (e : Option (Nat × List (Bytes × Bytes))) (a : Action) (np' : NPath) (q' : Option Bytes)
    (m' : Bytes) (e' : Option (Nat × List (Bytes × Bytes)))
    (hi : ErrOk e) (hact : ActOk (c.eff np) a) (h : hopOf c np q m e a = .again np' q' m' e') :
    ErrOk e' := by
  cases a with
  | internal n qq => simp only [hopOf, Hop.again.injEq] at h; rw [← h.2.2.2]; exact hi
  | error code =>
    simp only [hopOf] at h
    split at h
    · split at h
      · simp at h
      · split at h
        · simp only [Hop.again.injEq] at h
          rw [← h.2.2.2]
          intro ex hex
          simp only [Option.some.injEq, Prod.mk.injEq] at hex
          obtain ⟨hc, hx⟩ := hex
          subst hx
          have := challenge_of _ code [] hact hc
          rwa [List.append_nil] at this
        · simp at h
    · simp at h
    · simp at h
  | autoindex d => simp only [hopOf] at h; split at h <;> simp at h
  | file p s t => simp [hopOf] at h
  | redirect cd l => simp [hopOf] at h
  | text cd t => simp [hopOf] at h
  | close => simp [hopOf] at h
  | proxy up t => simp [hopOf] at h

theorem serveLoop_challenged (c : ServeCtx) (o : Bytes → Option Kind)
    (hg : c.v0.gates.req ≠ .refused 401 ∧ c.v0.gates.conn ≠ .refused 401) (hsv : RetFree c.sv) :
    ∀ fuel np q m e, ErrOk e → ((serveLoop c fuel np q m e).run o).Challenged
  | 0, np, q, m, e, _ => by simp only [serveLoop, SStep.run, Final.Challenged]
  | fuel + 1, np, q, m, e, hi => by
    simp only [serveLoop]
    split
    · simp only [SStep.run, Final.Challenged]
    rw [run_andThen]
    have hact := hopAt_act c np q m (fuel + 1) o hg hsv
    generalize (c.hopAt np q m (fuel + 1)).run o = b at hact
    split
    · rename_i f hf
      exact hopOf_challenged c np q m e b f hi hact hf
    · rename_i np' q' m' e' hf
      exact serveLoop_challenged c o hg hsv fuel np' q' m' e'
        (hopOf_again_challenged c np q m e b np' q' m' e' hi hact hf)

/-- **Every 401 the server answers carries a challenge** (RFC 9110 §11.6.1). For every
configuration whose servers' `return`s are not 401, every request, every file system and every
state of the limiter whose gates do not refuse with 401: if `serveRequest`'s answer has status 401
— an in-memory error, a directory listing, or an `error_page` file answering a 401, after any
number of internal redirects — its fields include `WWW-Authenticate: Basic realm="…"`. -/
theorem serveRequest_challenged (h : HttpConf) (port : Nat) (req : Request) (vars : Server → Vars)
    (users : Bytes → List (Bytes × Bytes)) (o : Bytes → Option Kind)
    (hret : ∀ sv ∈ h.servers, RetFree sv)
    (hg : ∀ sv, (vars sv).gates.req ≠ .refused 401 ∧ (vars sv).gates.conn ≠ .refused 401) :
    ((serveRequest h port req vars users).run o).Challenged := by
  unfold serveRequest
  split
  · simp [SStep.run, errorFinal, Final.Challenged]
  · rename_i sv hsv
    split
    · simp [SStep.run, errorFinal, Final.Challenged]
    · exact serveLoop_challenged _ o (hg sv) (hret sv (selectServer_port _ _ _ _ hsv).1) _ _ _ _ _
        (fun _ h => nomatch h)

theorem retOf_ne_401 (body : List Directive) (r : Nat × Option Bytes) (h : retOf body = some r) :
    r.1 ≠ 401 := by
  unfold retOf at h
  cases hf : body.find? (·.name == b!"return") with
  | none => rw [hf] at h; cases h
  | some d =>
    rw [hf] at h
    simp only [Option.bind_some] at h
    cases hp : parseReturn d.args with
    | error e => rw [hp] at h; simp [Except.toOption] at h
    | ok x =>
      rw [hp] at h
      simp only [Except.toOption, Option.some.injEq] at h
      subst h
      exact parseReturn_not401 d.args _ _ hp

/-- **No `return` of an accepted configuration answers 401**: every server's own `return` and every
location's is its block's first `return` (R27, `elabLocation_return_first`), and `parseReturn`
refuses 401 (R72). -/
theorem elabConfig_no_return_401 (ds : List Directive) (cfg : Config) (w : List String)
    (h : elabConfig ds = .ok (cfg, w)) : ∀ sv ∈ cfg.http.servers, RetFree sv := by
  obtain ⟨st, hst, hhttp, rfl, _⟩ := elabConfig_ok ds cfg w h
  rcases mainFold_http ds {} st hst with ⟨e, _, _⟩ | ⟨_, _, hd, _, hh⟩
  · rw [hhttp] at e; cases e
  obtain ⟨hb, _, _, hf⟩ := elabHttp_ok hd _ hh
  obtain ⟨svs, hsvs, he⟩ := httpFold_servers hb {} _ hf
  intro sv hsv
  have hsv' : sv ∈ svs := by rw [he] at hsv; simpa using hsv
  obtain ⟨sd, _, sv0, hsv0, hsveq⟩ := Forall2.mem_right hsvs sv hsv'
  have hret : sv.ret = sv0.ret := by rw [hsveq]
  have hlocs : sv.locations = sv0.locations := by rw [hsveq]
  refine ⟨fun r hr => ?_, fun l hl r hr => ?_⟩
  · obtain ⟨body, _, hb0⟩ := elabServer_ret sd sv0 hsv0
    rw [hret, hb0] at hr
    exact retOf_ne_401 body r hr
  · obtain ⟨_, _, _, hls, _⟩ := elabServer_locations sd sv0 hsv0
    rw [hlocs] at hl
    obtain ⟨ld, _, hld⟩ := Forall2.mem_right hls l hl
    obtain ⟨lb, _, hlb⟩ := elabLocation_return_first ld l hld
    rw [hlb] at hr
    exact retOf_ne_401 lb r hr

/-- The servers a connection sees (`atLocal`, R41) keep their `return`s. -/
theorem atLocal_retFree (h : HttpConf) (la : ClientAddr) (port : Nat)
    (hret : ∀ sv ∈ h.servers, RetFree sv) : ∀ sv ∈ (h.atLocal la port).servers, RetFree sv := by
  intro sv hsv
  obtain ⟨s0, hs0, heq, -⟩ := localServers_mem h.servers la port sv hsv
  rw [heq]
  exact hret s0 hs0

end LeanNginx.Spec
