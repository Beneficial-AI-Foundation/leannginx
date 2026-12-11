import LeanNginx.SpecShellProxy

/-!
# Whole connections, run over the model

`Shell.handle` answers one request; `Shell.connLoop` runs a connection; `Shell.serveConn` is what
`lnginx` runs for every accepted connection (`Main.serveConn` calls it with the real effects).
Here they run over the pure model, for every world: every byte stream the client sends, split
into reads in every way, with timeouts, resets and failed writes anywhere; every stream of `stat`
answers; every file snapshot; every upstream behaviour; every clock.

`ConnTrace` is the grammar of what a connection does on its channel: a sequence of exchanges,
each reading exactly the bytes of one request (`RequestWire`, from the bytes left over by the
previous one) and answering it as `answerRequest` decided, kept open only after a head that said
`keep-alive`; then exactly one close, after which nothing happens. A read that times out, sees
the peer close or fails is immediately followed by that close.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace LeanNginx.Spec

open LeanNginx LeanNginx.Shell LeanNginx.Model LeanNginx.Proofs

variable (S : Snap)

/-- Two facts about the same run hold together (the events appended are the same). -/
theorem Sat.and {α : Type} {x : M α} {Q1 Q2 : Except IO.Error α → List Ev → Prop}
    (h1 : Sat x Q1) (h2 : Sat x Q2) : Sat x (fun r es => Q1 r es ∧ Q2 r es) := by
  intro w hw
  obtain ⟨hi, es1, ht1, hq1⟩ := h1 w hw
  obtain ⟨_, es2, ht2, hq2⟩ := h2 w hw
  have : es1 = es2 := List.append_cancel_left (ht1.symm.trans ht2)
  subst this
  exact ⟨hi, es1, ht1, hq1, hq2⟩

/-! ## The answer to one request -/

/-- `f` is what the stat program `p` gives for some answers to its questions. -/
def _root_.LeanNginx.SStep.Yields : SStep → Final → Prop
  | .done f, g => f = g
  | .stat _ k, g => ∃ a, (k a).Yields g

/-- `runServe` asks the program's questions (no network event) and returns what the program
gives for the answers it got. -/
theorem sat_runServe : ∀ p : SStep,
    Sat (runServe (mops S) p) (fun r es => es = [] ∧ ∃ f, r = .ok f ∧ p.Yields f) := by
  intro p
  induction p with
  | done f =>
    unfold runServe
    exact Sat.pure ⟨rfl, f, rfl, rfl⟩
  | stat q k ih =>
    unfold runServe
    refine Sat.bind (sat_stat S q) (fun a es1 h1 => ?_) (fun e es1 h1 => by
      obtain ⟨_, k, hk⟩ := h1; cases hk)
    obtain ⟨rfl, -⟩ := h1
    exact Sat.mono (ih a) (fun r es h => by
      obtain ⟨rfl, f, hf, hy⟩ := h
      exact ⟨rfl, f, hf, a, hy⟩)

/-- The exact bytes of an in-memory answer. -/
theorem sat_sendSimple_bytes (ch : Chan) (sc : Bytes) (sni : Option Bytes) (cx : Shell.Ctx)
    (head keep : Bool) (code : Nat) (ct body : Bytes) (extra : List (Bytes × Bytes)) :
    Sat (sendSimple (mops S) cx (mLink ch sc sni) head keep code ct body extra)
      (fun r es => ∃ t, es = [.send ch (bytesOf (simpleWire head code
        (baseHeaders cx.http.serverTokens (httpDate t)) ct body (extra ++ [connHeader keep])))]) := by
  unfold sendSimple
  refine Sat.bind (sat_baseHeadersNow S cx) (fun base es1 h1 => ?_)
    (fun e es1 h1 => by obtain ⟨_, t, ht⟩ := h1; cases ht)
  obtain ⟨rfl, t, ht⟩ := h1
  cases ht
  refine Sat.bind (sat_sendB ch sc sni _) (fun _ es2 h2 => ?_) (fun e es2 h2 => ⟨t, by simpa using h2⟩)
  subst h2
  exact Sat.pure ⟨t, by simp⟩

/-- The answer the shell sends for `f` (an internal-redirect cycle is a 500). -/
def finalOf (cx : Shell.Ctx) : Final → Final
  | .cycle _ => cycleFinal cx.http
  | f => f

/-- What answering one request did on `ch`: an `Answered` response (keep-alive only when the
request allows it, and the connection stays open only after a head saying so), the upstream side
in `UpShape`, and the response is the one `answerRequest` decided for some answers to its file
questions: an in-memory answer is exactly `simpleWire` of it, `return 444` writes nothing. -/
def Handled (cx : Shell.Ctx) (ch : Chan) (sc : Bytes) (sni : Option Bytes) (req : Request)
    (r : Except IO.Error Out) (A : List Ev) : Prop :=
  Answered ch req.minor (cx.http.keepaliveTimeout != 0 && req.keepAlive) (KeepOK r) A ∧ UpShape A ∧
  ∃ f, (answerRequest cx.http cx.port (sc == b!"https") sni req
      (requestVars cx.port (ofStr cx.peer) cx.client sc req) (usersFor cx.users)).Yields f ∧
    (∀ code ct b ex, finalOf cx f = .simple code ct b ex → ∃ t,
      txData ch A = simpleWire (req.method == b!"HEAD") code
        (baseHeaders cx.http.serverTokens (httpDate t)) ct b
        (ex ++ [connHeader (keepAfter cx.http.keepaliveTimeout req code true)])) ∧
    (finalOf cx f = .close → A = [])

theorem answered_nil (ch : Chan) (minor : Nat) (canKeep : Bool) (r : Except IO.Error Out)
    (h : ∀ o, r = .ok o → o.keep = false) : Answered ch minor canKeep (KeepOK r) [] :=
  ⟨fun _ h => absurd h List.not_mem_nil, [], interims_nil _,
    .inl ⟨rfl, fun o ho hk => by rw [h o ho] at hk; exact hk⟩⟩

/-- `sendAnswer` sends the answer `F = finalOf cx f` of a program that yields `f`. -/
theorem sat_sendAnswer (cx : Shell.Ctx) (ch : Chan) (hc : ClientCh ch) (sc : Bytes)
    (sni : Option Bytes) (req : Request) (body : ByteArray) (f F : Final)
    (hy : (answerRequest cx.http cx.port (sc == b!"https") sni req
      (requestVars cx.port (ofStr cx.peer) cx.client sc req) (usersFor cx.users)).Yields f)
    (hF : finalOf cx f = F) :
    Sat (sendAnswer (mops S) cx (mLink ch sc sni) req body F) (Handled cx ch sc sni req) := by
  have hcan := fun code => keepAfter_canKeep (ka := cx.http.keepaliveTimeout) (req := req)
    (code := code) (c := true)
  cases F with
  | simple code ct b ex =>
    unfold sendAnswer
    refine Sat.mono (Sat.and (sat_sendSimple' S ch sc sni cx _ _ code ct b ex req.minor _ (hcan code))
      (sat_sendSimple_bytes S ch sc sni cx _ _ code ct b ex)) (fun r es h => ?_)
    obtain ⟨⟨hs, ha, -⟩, t, hb⟩ := h
    refine ⟨ha, upShape_nil (upOnly_sends hc hs), f, hy, fun code' ct' b' ex' h' => ?_,
      fun h' => by rw [hF] at h'; cases h'⟩
    rw [hF] at h'
    cases h'
    exact ⟨t, by simp [hb, txData, bytesOf_toList]⟩
  | listing dir uri code ex =>
    unfold sendAnswer
    refine Sat.bind (sat_listDir S dir) (fun ents es3 h3 => ?_) (fun e es3 h3 => ?_)
    · subst h3
      refine Sat.mono (sat_sendSimple' S ch sc sni cx _ _ code _ _ ex req.minor _ (hcan code))
        (fun r es h => ?_)
      exact ⟨by simpa using h.2.1, upShape_nil (by simpa using upOnly_sends hc h.1), f, hy,
        fun _ _ _ _ h' => (by rw [hF] at h'; cases h'), fun h' => by rw [hF] at h'; cases h'⟩
    · subst h3
      exact ⟨answered_nil ch _ _ _ (fun o h => by cases h), upShape_nil rfl, f, hy,
        fun _ _ _ _ h' => (by rw [hF] at h'; cases h'), fun _ => rfl⟩
  | file path size mtime eff err =>
    unfold sendAnswer
    refine Sat.mono (sat_sendFile S ch sc sni cx req path size mtime eff err) (fun r es h => ?_)
    exact ⟨h.2, upShape_nil (upOnly_sends hc h.1), f, hy,
      fun _ _ _ _ h' => (by rw [hF] at h'; cases h'), fun h' => by rw [hF] at h'; cases h'⟩
  | proxy up target method fwd adds sets pv =>
    unfold sendAnswer
    refine Sat.mono (sat_proxyRequest S cx ch hc sc sni req _ up target method adds sets pv)
      (fun r es h => ?_)
    exact ⟨h.1, h.2.1, f, hy,
      fun _ _ _ _ h' => (by rw [hF] at h'; cases h'), fun h' => by rw [hF] at h'; cases h'⟩
  | close =>
    unfold sendAnswer
    exact Sat.pure ⟨answered_nil ch _ _ _ (fun o h => by cases h; rfl), upShape_nil rfl, f, hy,
      fun _ _ _ _ h' => (by rw [hF] at h'; cases h'), fun _ => rfl⟩
  | cycle uri =>
    unfold sendAnswer
    exact Sat.pure ⟨answered_nil ch _ _ _ (fun o h => by cases h; rfl), upShape_nil rfl, f, hy,
      fun _ _ _ _ h' => (by rw [hF] at h'; cases h'), fun _ => rfl⟩

theorem sat_handle (cx : Shell.Ctx) (ch : Chan) (hc : ClientCh ch) (sc : Bytes) (sni : Option Bytes)
    (req : Request) (body : ByteArray) :
    Sat (handle (mops S) cx (mLink ch sc sni) req body) (Handled cx ch sc sni req) := by
  unfold handle
  refine Sat.bind (sat_runServe S _) (fun f es1 h1 => ?_) (fun e es1 h1 => by
    obtain ⟨_, f, hf, _⟩ := h1; cases hf)
  obtain ⟨rfl, f0, hf, hy⟩ := h1
  cases hf
  split
  · rename_i uri
    refine Sat.bind (sat_warn S _) (fun _ es h => ?_) (fun e es h => by cases h.2)
    obtain ⟨rfl, -⟩ := h
    exact Sat.mono (sat_sendAnswer S cx ch hc sc sni req body _ _ hy rfl) (fun r es h => by simpa using h)
  · rename_i hnc
    refine Sat.mono (sat_sendAnswer S cx ch hc sc sni req body f f hy ?_) (fun r es h => by simpa using h)
    cases f <;> simp_all [finalOf]

end LeanNginx.Spec
