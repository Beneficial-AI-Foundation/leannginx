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

/-- The answer the shell sends for `f` (an internal-redirect cycle is a 500, and so is a `limit`
question left after the shell's question budget). -/
def finalOf (cx : Shell.Ctx) : Final → Final
  | .cycle _ => cycleFinal cx.http
  | .limit .. => errorFinal cx.http 500 []
  | f => f

/-- What answering one request did on `ch`: an `Answered` response (keep-alive only when the
request allows it, and the connection stays open only after a head saying so), the upstream side
in `UpShape`, and the response is the one `answerRequest` decided for some answers to its file
questions, with the `limit_req`/`limit_conn` gates `g` the limiter decided (`withGates`; see
`SpecShellLimit.lean` for the limiter's side): an in-memory answer is exactly `simpleWire` of it,
`return 444` writes nothing. -/
def Handled (cx : Shell.Ctx) (ch : Chan) (sc : Bytes) (sni : Option Bytes) (req : Request)
    (r : Except IO.Error Out) (A : List Ev) : Prop :=
  Answered ch req.minor (cx.http.keepaliveTimeout != 0 && req.keepAlive) (KeepOK r) A ∧ UpShape A ∧
  ∃ g f, (answerRequest cx.http cx.port (sc == b!"https") sni req
      (withGates g (requestVars cx.port (ofStr cx.peer) cx.client sc req)) (usersFor cx.users)).Yields f ∧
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
    (sni : Option Bytes) (req : Request) (body : ByteArray) (g : Gates) (f F : Final)
    (hy : (answerRequest cx.http cx.port (sc == b!"https") sni req
      (withGates g (requestVars cx.port (ofStr cx.peer) cx.client sc req)) (usersFor cx.users)).Yields f)
    (hF : finalOf cx f = F) :
    Sat (sendAnswer (mops S) cx (mLink ch sc sni) req body F) (Handled cx ch sc sni req) := by
  have hcan := fun code => keepAfter_canKeep (ka := cx.http.keepaliveTimeout) (req := req)
    (code := code) (c := true)
  cases F with
  | simple code ct b ex =>
    unfold sendAnswer
    refine Sat.mono (Sat.and (sat_sendSimple_ch S ch sc sni cx _ _ code ct b ex req.minor _ (hcan code))
      (sat_sendSimple_bytes S ch sc sni cx _ _ code ct b ex)) (fun r es h => ?_)
    obtain ⟨⟨hs, ha, -⟩, t, hb⟩ := h
    refine ⟨ha, upShape_nil (upOnly_sends hc hs), g, f, hy, fun code' ct' b' ex' h' => ?_,
      fun h' => by rw [hF] at h'; cases h'⟩
    rw [hF] at h'
    cases h'
    exact ⟨t, by simp [hb, txData, bytesOf_toList]⟩
  | listing dir uri code ex =>
    unfold sendAnswer
    refine Sat.bind (sat_listDir S dir) (fun ents es3 h3 => ?_) (fun e es3 h3 => ?_)
    · subst h3
      refine Sat.mono (sat_sendSimple_ch S ch sc sni cx _ _ code _ _ ex req.minor _ (hcan code))
        (fun r es h => ?_)
      exact ⟨by simpa using h.2.1, upShape_nil (by simpa using upOnly_sends hc h.1), g, f, hy,
        fun _ _ _ _ h' => (by rw [hF] at h'; cases h'), fun h' => by rw [hF] at h'; cases h'⟩
    · subst h3
      exact ⟨answered_nil ch _ _ _ (fun o h => by cases h), upShape_nil rfl, g, f, hy,
        fun _ _ _ _ h' => (by rw [hF] at h'; cases h'), fun _ => rfl⟩
  | file path size mtime eff err =>
    unfold sendAnswer
    refine Sat.mono (sat_sendFile S ch sc sni cx req path size mtime eff err) (fun r es h => ?_)
    exact ⟨h.2, upShape_nil (upOnly_sends hc h.1), g, f, hy,
      fun _ _ _ _ h' => (by rw [hF] at h'; cases h'), fun h' => by rw [hF] at h'; cases h'⟩
  | proxy up target method fwd adds sets pv =>
    unfold sendAnswer
    refine Sat.mono (sat_proxyRequest S cx ch hc sc sni req _ up target method adds sets pv)
      (fun r es h => ?_)
    exact ⟨h.1, h.2.1, g, f, hy,
      fun _ _ _ _ h' => (by rw [hF] at h'; cases h'), fun h' => by rw [hF] at h'; cases h'⟩
  | close =>
    unfold sendAnswer
    exact Sat.pure ⟨answered_nil ch _ _ _ (fun o h => by cases h; rfl), upShape_nil rfl, g, f, hy,
      fun _ _ _ _ h' => (by rw [hF] at h'; cases h'), fun _ => rfl⟩
  | limit a hop =>
    unfold sendAnswer
    exact Sat.pure ⟨answered_nil ch _ _ _ (fun o h => by cases h; rfl), upShape_nil rfl, g, f, hy,
      fun _ _ _ _ h' => (by rw [hF] at h'; cases h'), fun _ => rfl⟩
  | cycle uri =>
    unfold sendAnswer
    exact Sat.pure ⟨answered_nil ch _ _ _ (fun o h => by cases h; rfl), upShape_nil rfl, g, f, hy,
      fun _ _ _ _ h' => (by rw [hF] at h'; cases h'), fun _ => rfl⟩

theorem sat_answerFinal (cx : Shell.Ctx) (ch : Chan) (hc : ClientCh ch) (sc : Bytes)
    (sni : Option Bytes) (req : Request) (body : ByteArray) (g : Gates) (f : Final)
    (hy : (answerRequest cx.http cx.port (sc == b!"https") sni req
      (withGates g (requestVars cx.port (ofStr cx.peer) cx.client sc req)) (usersFor cx.users)).Yields f) :
    Sat (answerFinal (mops S) cx (mLink ch sc sni) req body f) (Handled cx ch sc sni req) := by
  cases f with
  | cycle uri =>
    unfold answerFinal
    refine Sat.bind (sat_warn S _) (fun _ es h => ?_) (fun e es h => by cases h.2)
    obtain ⟨rfl, -⟩ := h
    exact Sat.mono (sat_sendAnswer S cx ch hc sc sni req body g _ _ hy rfl) (fun r es h => by simpa using h)
  | limit a hop =>
    unfold answerFinal
    exact sat_sendAnswer S cx ch hc sc sni req body g _ _ hy rfl
  | simple code ct b ex => exact sat_sendAnswer S cx ch hc sc sni req body g _ _ hy rfl
  | file p size mtime eff err => exact sat_sendAnswer S cx ch hc sc sni req body g _ _ hy rfl
  | listing dir uri code ex => exact sat_sendAnswer S cx ch hc sc sni req body g _ _ hy rfl
  | close => exact sat_sendAnswer S cx ch hc sc sni req body g _ _ hy rfl
  | proxy up target method fwd adds sets pv => exact sat_sendAnswer S cx ch hc sc sni req body g _ _ hy rfl

theorem sat_release (cx : Shell.Ctx) (held : List LimitConn) :
    Sat (release (mops S) cx held) (fun r es => es = [] ∧ r = .ok ()) := by
  unfold release
  split
  · exact Sat.pure ⟨rfl, rfl⟩
  · refine Sat.bind (sat_limitCall S _) (fun _ es h => ?_) (fun e es h => by obtain ⟨_, x, hx⟩ := h; cases hx)
    obtain ⟨rfl, -⟩ := h
    exact Sat.pure ⟨rfl, rfl⟩

/-- Giving back places writes nothing on the network: `withRelease held x` does what `x` does. -/
theorem sat_withRelease (cx : Shell.Ctx) (held : List LimitConn) (x : M Out)
    {Q : Except IO.Error Out → List Ev → Prop} (hx : Sat x Q) :
    Sat (withRelease (mops S) cx held x) Q := by
  unfold withRelease
  refine Sat.bind (Q1 := Q) (Sat.tryCatch hx (fun a es h => h) (fun e es1 h1 => ?_))
    (fun out es1 h1 => ?_) (fun e es1 h1 => h1)
  · refine Sat.bind (sat_release S cx held) (fun _ es2 h2 => ?_) (fun e es2 h2 => by cases h2.2)
    obtain ⟨rfl, -⟩ := h2
    exact Sat.throw (by simpa using h1)
  · refine Sat.bind (sat_release S cx held) (fun _ es2 h2 => ?_) (fun e es2 h2 => by cases h2.2)
    obtain ⟨rfl, -⟩ := h2
    exact Sat.pure (by simpa using h1)

theorem sat_pause (d : Nat) : Sat (pause (mops S) d) (fun r es => es = [] ∧ r = .ok ()) := by
  unfold pause
  split
  · exact sat_sleep S d
  · exact Sat.pure ⟨rfl, rfl⟩

theorem sat_gated (cx : Shell.Ctx) (ch : Chan) (hc : ClientCh ch) (sc : Bytes) (sni : Option Bytes)
    (req : Request) (body : ByteArray) : ∀ (n : Nat) (g : Gates),
    Sat (gated (mops S) cx (mLink ch sc sni) req body n g) (Handled cx ch sc sni req) := by
  intro n
  induction n with
  | zero =>
    intro g
    unfold gated
    refine Sat.bind (sat_runServe S _) (fun f es1 h1 => ?_) (fun e es1 h1 => by
      obtain ⟨_, f, hf, _⟩ := h1; cases hf)
    obtain ⟨rfl, f0, hf, hy⟩ := h1
    cases hf
    exact Sat.mono (sat_answerFinal S cx ch hc sc sni req body g f hy) (fun r es h => by simpa using h)
  | succ n ih =>
    intro g
    unfold gated
    refine Sat.bind (sat_runServe S _) (fun f es1 h1 => ?_) (fun e es1 h1 => by
      obtain ⟨_, f, hf, _⟩ := h1; cases hf)
    obtain ⟨rfl, f0, hf, hy⟩ := h1
    cases hf
    cases f with
    | limit a hop =>
      try dsimp only
      refine Sat.bind (sat_monoMs S) (fun now es2 h2 => ?_) (fun e es2 h2 => by
        obtain ⟨_, t, ht⟩ := h2; cases ht)
      obtain ⟨rfl, -⟩ := h2
      refine Sat.bind (sat_limitCall S _) (fun r es3 h3 => ?_) (fun e es3 h3 => by
        obtain ⟨_, x, hx⟩ := h3; cases hx)
      obtain ⟨rfl, -⟩ := h3
      refine Sat.mono (sat_withRelease S cx _ _ ?_) (fun r es h => by simpa using h)
      refine Sat.bind (sat_pause S _) (fun _ es4 h4 => ?_) (fun e es4 h4 => by cases h4.2)
      obtain ⟨rfl, -⟩ := h4
      exact Sat.mono (ih _) (fun r es h => by simpa using h)
    | cycle uri =>
      exact Sat.mono (sat_answerFinal S cx ch hc sc sni req body g _ hy) (fun r es h => by simpa using h)
    | simple code ct b ex =>
      exact Sat.mono (sat_answerFinal S cx ch hc sc sni req body g _ hy) (fun r es h => by simpa using h)
    | file p size mtime eff err =>
      exact Sat.mono (sat_answerFinal S cx ch hc sc sni req body g _ hy) (fun r es h => by simpa using h)
    | listing dir uri code ex =>
      exact Sat.mono (sat_answerFinal S cx ch hc sc sni req body g _ hy) (fun r es h => by simpa using h)
    | close =>
      exact Sat.mono (sat_answerFinal S cx ch hc sc sni req body g _ hy) (fun r es h => by simpa using h)
    | proxy up target method fwd adds sets pv =>
      exact Sat.mono (sat_answerFinal S cx ch hc sc sni req body g _ hy) (fun r es h => by simpa using h)

theorem sat_handle (cx : Shell.Ctx) (ch : Chan) (hc : ClientCh ch) (sc : Bytes) (sni : Option Bytes)
    (req : Request) (body : ByteArray) :
    Sat (handle (mops S) cx (mLink ch sc sni) req body) (Handled cx ch sc sni req) :=
  sat_gated S cx ch hc sc sni req body 3 {}

/-! ## The connection loop -/

/-- A chunked request's wire, from the decoder's run over the bytes after its head. -/
theorem chunked_wire_feed (buf : ByteArray) (mb : Nat) (req : Request) (line : Bytes)
    (piece : ByteArray) (h : connStep buf 0 mb = .chunked req line piece) (X : Bytes) (used : Nat)
    (out : Bytes) (rest : ByteArray)
    (hf : chunkFeed mb .start 0 (piece.data.toList ++ X) = (.done used, out))
    (hd : (piece.data.toList ++ X).drop used = rest.data.toList) :
    ∃ w, buf.data.toList ++ X = w ++ rest.data.toList ∧ RequestWire req out w := by
  obtain ⟨hs, he, bs, hfr, rfl⟩ := (connStep_spec buf 0 mb).2.2.2.1 req line piece h
  obtain ⟨hsplit, hpre, hsep, hp, hc, _, _⟩ := frame_chunked buf 0 mb req hs he bs hfr
  obtain ⟨_, _, cs, zs, x, tr, hok, htake, hbody⟩ := chunkFeed_sound mb _ out used hf
  refine ⟨buf.data.toList.take hs ++ buf.data.toList.extract hs he ++
    buf.data.toList.extract he bs ++ chunkedWire cs zs x tr, ?_,
    ⟨buf.data.toList.take hs, buf.data.toList.extract hs he, buf.data.toList.extract he bs,
      hpre, hsep, hp, .inr ⟨hc, cs, zs, x, tr, hok, hbody, rfl⟩⟩⟩
  rw [ba_extract_end] at htake hd
  have e1 : buf.data.toList ++ X =
      (buf.data.toList.take hs ++ buf.data.toList.extract hs he ++ buf.data.toList.extract he bs) ++
        (buf.data.toList.drop bs ++ X) := by
    conv => lhs; rw [hsplit]
    simp only [List.append_assoc]
  rw [e1, ← List.take_append_drop used (buf.data.toList.drop bs ++ X), htake, hd]
  simp only [List.append_assoc]

/-- `bodyStep`: a step that is not `readBody` is passed on unchanged with no event. For
`readBody req need`: at most one `100 Continue` (only if `req` asks for it), then reads; when the
body is complete the step is `serve` of the same request, whose wire is the bytes held followed
by the data read. -/
theorem sat_bodyStep (ch : Chan) (sc : Bytes) (sni : Option Bytes) (mb fuel : Nat) (buf : ByteArray)
    (s : ConnStep) (hs : s = connStep buf 0 mb) :
    Sat (bodyStep (mLink ch sc sni) mb fuel buf s)
      (fun r es => (es = [] ∧ r = .ok s ∧ ∀ req need, s ≠ .readBody req need) ∨
        ∃ req need, s = .readBody req need ∧ ∃ C R, es = C ++ R ∧
          (C = [] ∨ (req.wants100Continue = true ∧ C = [continueEv ch])) ∧ ReadsEnd ch R ∧
          ∀ s', r = .ok s' → s' = .readBody req need ∨ (DataReads ch R ∧ ∃ line body rest,
            s' = .serve req line body rest ∧ ∃ w, buf.data.toList ++ rxData ch R = w ++ rest.data.toList ∧
              RequestWire req body.data.toList w)) := by
  cases s
  case readBody req need =>
    unfold bodyStep
    dsimp only
    have hrest : ∀ C : List Ev, (C = [] ∨ (req.wants100Continue = true ∧ C = [continueEv ch])) →
        Sat (do
          let a ← readBody (mLink ch sc sni) need clientBodyTimeoutMs fuel buf
          match a with
          | some all => pure (connStep all 0 mb)
          | none => pure (ConnStep.readBody req need))
        (fun r es => ∃ req' need', ConnStep.readBody req need = .readBody req' need' ∧ ∃ C' R,
          C ++ es = C' ++ R ∧
          (C' = [] ∨ (req'.wants100Continue = true ∧ C' = [continueEv ch])) ∧ ReadsEnd ch R ∧
          ∀ s', r = .ok s' → s' = .readBody req' need' ∨ (DataReads ch R ∧ ∃ line body rest,
            s' = .serve req' line body rest ∧ ∃ w, buf.data.toList ++ rxData ch R = w ++ rest.data.toList ∧
              RequestWire req' body.data.toList w)) := by
      intro C hC
      refine Sat.bind (sat_readBody ch sc sni need _ fuel buf) (fun a es2 h2 => ?_)
        (fun e es2 h2 => ⟨req, need, rfl, C, es2, rfl, hC, h2.1, fun _ h => by cases h⟩)
      split
      · rename_i all
        refine Sat.pure ⟨req, need, rfl, C, es2, by simp, hC, h2.1, fun s' hs' => .inr ?_⟩
        cases hs'
        obtain ⟨hb, hd, hn⟩ := h2.2 all rfl
        have hall : all = buf ++ ⟨(rxData ch es2).toArray⟩ :=
          ba_eq_of_toList (by simp [ba_append_toList, hb])
        obtain ⟨line, hl⟩ := connStep_readBody_append buf ⟨(rxData ch es2).toArray⟩ 0 mb req need
          (noEndBefore_zero buf) hs.symm (hall ▸ hn)
        rw [← hall] at hl
        obtain ⟨w, hw, hrw⟩ := connStep_serve_wire all 0 mb req line _ _ hl
        exact ⟨hd, line, _, _, hl, w, by rw [← hb]; exact hw, hrw⟩
      · exact Sat.pure ⟨req, need, rfl, C, es2, by simp, hC, h2.1,
          fun s' hs' => .inl (by cases hs'; rfl)⟩
    split
    · rename_i hw
      refine Sat.bind (sat_sendB ch sc sni continueWire) (fun _ es1 h1 => ?_)
        (fun e es1 h1 => .inr ⟨req, need, rfl, es1, [], by simp, .inr ⟨hw, h1⟩, readsEnd_nil ch,
          fun _ h => by cases h⟩)
      subst h1
      exact Sat.mono (hrest [continueEv ch] (.inr ⟨hw, rfl⟩)) (fun r es h => .inr h)
    · exact Sat.mono (hrest [] (.inl rfl)) (fun r es h => .inr (by simpa using h))
  all_goals
    unfold bodyStep
    exact Sat.pure (.inl ⟨rfl, rfl, fun _ _ h => by cases h⟩)

theorem sat_accessLog (cx : Shell.Ctx) (line : Bytes) (req? : Option Request) (out : Out) :
    Sat (accessLog (mops S) cx line req? out) (fun r es => es = [] ∧ r = .ok ()) := by
  unfold accessLog
  split
  · exact Sat.pure ⟨rfl, rfl⟩
  · refine Sat.bind (sat_nowSecs S) (fun t es h => ?_) (fun e es h => by obtain ⟨_, t, ht⟩ := h; cases ht)
    obtain ⟨rfl, -⟩ := h
    exact Sat.mono (sat_logLine S _) (fun r es h => by simpa using h)

/-- The bytes `b` hold a request head that parses to `q`. -/
def HeadIn (b : Bytes) (q : Request) : Prop := ∃ i j, parseRequest (b.extract i j) = .ok q

/-- The reads `R` from `pend` were all made while the request's head was incomplete: before each
of them, the bytes held (`pend` and the data of the reads before it) did not yet hold a whole head
(`connStep` still said `readHead`). So once a head is complete nothing more is read before the
server acts on it: a `100 Continue` right after `R` is sent without waiting for any content
(RFC 9110 §10.1.1). -/
def HeadReads (mb : Nat) (ch : Chan) (pend : Bytes) (R : List Ev) : Prop :=
  ∀ j, j < R.length → ∀ b : ByteArray, b.data.toList = pend ++ rxData ch (R.take j) →
    ∃ k, connStep b 0 mb = .readHead k

theorem headReads_nil (mb : Nat) (ch : Chan) (pend : Bytes) : HeadReads mb ch pend [] :=
  fun j hj => by simp at hj

/-- A `100 Continue` sent at the end of a connection answers an HTTP/1.1 head read on it that
asked for one. -/
def ContinueOK (ch : Chan) (b : Bytes) (C : List Ev) : Prop :=
  C = [] ∨ (C = [continueEv ch] ∧ ∃ q, q.wants100Continue = true ∧ HeadIn b q)

/-- One exchange on `ch`: data reads (`R1`), at most one `100 Continue` (only if the request
asks for it), data reads (`R2`), then the answer (`A`). The bytes held before (`pend`) followed by
the data read are exactly the request's wire followed by what is held after (`pend'`); the answer
is `Handled`; and the connection goes on only if the answer kept it (which needs a head saying
`keep-alive`). -/
def Exchange (cx : Shell.Ctx) (ch : Chan) (sc : Bytes) (sni : Option Bytes) (pend pend' : Bytes)
    (keep : Bool) (E : List Ev) : Prop :=
  ∃ R1 C R2 A req body w r, E = R1 ++ C ++ R2 ++ A ∧ DataReads ch R1 ∧
    HeadReads (bodyLimit cx.http) ch pend R1 ∧ DataReads ch R2 ∧
    (C = [] ∨ (req.wants100Continue = true ∧ C = [continueEv ch])) ∧
    pend ++ rxData ch (R1 ++ R2) = w ++ pend' ∧ RequestWire req body w ∧
    Handled cx ch sc sni req r A ∧ (keep = true → ∃ o, r = .ok o ∧ o.keep = true)

/-- **What a connection does on its channel `ch`**, from the bytes `pend` already held: exchanges
(each kept open only after a `keep-alive` head), ending with exactly one close, after which
nothing happens. The ending is one of: reads that stop (at most one 100 Continue among them; the
last read, if it did not return data, is a timeout, the peer closing, or an error, and the close
follows it at once); a refused request (nginx's error page with `Connection: close`); or a last
exchange. -/
inductive ConnTrace (cx : Shell.Ctx) (ch : Chan) (sc : Bytes) (sni : Option Bytes) :
    Bytes → List Ev → Prop
  | close {pend : Bytes} {D C R : List Ev} : DataReads ch D → HeadReads (bodyLimit cx.http) ch pend D →
      ContinueOK ch (pend ++ rxData ch D) C →
      ReadsEnd ch R → ConnTrace cx ch sc sni pend (D ++ C ++ R ++ [.close ch])
  | refuse {pend : Bytes} {D C R A : List Ev} : DataReads ch D → HeadReads (bodyLimit cx.http) ch pend D →
      ContinueOK ch (pend ++ rxData ch D) C →
      DataReads ch R → Sends ch A →
      (∃ code fs bd, txData ch A = renderHead code fs ++ bd ∧ HeadOk true fs false) →
      ConnTrace cx ch sc sni pend (D ++ C ++ R ++ A ++ [.close ch])
  | keep {pend pend' : Bytes} {E rest : List Ev} : Exchange cx ch sc sni pend pend' true E →
      ConnTrace cx ch sc sni pend' rest → ConnTrace cx ch sc sni pend (E ++ rest)
  | last {pend pend' : Bytes} {E : List Ev} : Exchange cx ch sc sni pend pend' false E →
      ConnTrace cx ch sc sni pend (E ++ [.close ch])

/-- What `connLoop` leaves: a `ConnTrace` when it returns; when it throws, a `ConnTrace` once the
caller has closed the connection (`serveConn` always does). -/
def LoopTrace (cx : Shell.Ctx) (ch : Chan) (sc : Bytes) (sni : Option Bytes) (pend : Bytes)
    (r : Except IO.Error Unit) (es : List Ev) : Prop :=
  (r = .ok () → ConnTrace cx ch sc sni pend es) ∧
  (∀ e, r = .error e → ConnTrace cx ch sc sni pend (es ++ [.close ch]))

/-- The rest of an exchange once the request is read: answer, log, and go on or close. -/
theorem sat_exchange_rest (cx : Shell.Ctx) (ch : Chan) (hc : ClientCh ch) (sc : Bytes)
    (sni : Option Bytes) (n : Nat)
    (ih : ∀ buf first, Sat (connLoop (mops S) cx (mLink ch sc sni) n buf first)
      (LoopTrace cx ch sc sni buf.data.toList))
    (pend : Bytes) (R1 C R2 : List Ev) (req : Request) (line : Bytes) (body rest : ByteArray)
    (w : Bytes) (hR1 : DataReads ch R1) (hH : HeadReads (bodyLimit cx.http) ch pend R1)
    (hR2 : DataReads ch R2)
    (hC : C = [] ∨ (req.wants100Continue = true ∧ C = [continueEv ch]))
    (hw : pend ++ rxData ch (R1 ++ R2) = w ++ rest.data.toList)
    (hrw : RequestWire req body.data.toList w) :
    Sat (do
        let out ← handle (mops S) cx (mLink ch sc sni) req body
        accessLog (mops S) cx line (some req) out
        if out.keep then connLoop (mops S) cx (mLink ch sc sni) n rest false
        else closeConn (mLink ch sc sni))
      (fun r es => LoopTrace cx ch sc sni pend r (R1 ++ C ++ R2 ++ es)) := by
  refine Sat.bind (sat_handle S cx ch hc sc sni req body) (fun out es3 h3 => ?_)
    (fun e es3 h3 => ⟨fun h => (by cases h), fun e' _ => .last
      ⟨R1, C, R2, es3, req, _, w, .error e, rfl, hR1, hH, hR2, hC, hw, hrw, h3, fun h => by cases h⟩⟩)
  refine Sat.bind (sat_accessLog S cx line _ out) (fun _ es4 h4 => ?_) (fun e es4 h4 => by cases h4.2)
  obtain ⟨rfl, -⟩ := h4
  split
  · rename_i hk
    refine Sat.mono (ih rest false) (fun r es5 h5 => ⟨fun hr => ?_, fun e he => ?_⟩)
    · have := ConnTrace.keep (⟨R1, C, R2, es3, req, _, w, .ok out, rfl, hR1, hH, hR2, hC, hw, hrw, h3,
        fun _ => ⟨out, rfl, hk⟩⟩ : Exchange cx ch sc sni pend rest.data.toList true _) (h5.1 hr)
      simpa using this
    · have := ConnTrace.keep (⟨R1, C, R2, es3, req, _, w, .ok out, rfl, hR1, hH, hR2, hC, hw, hrw, h3,
        fun _ => ⟨out, rfl, hk⟩⟩ : Exchange cx ch sc sni pend rest.data.toList true _) (h5.2 e he)
      simpa using this
  · refine Sat.mono (sat_closeConn ch sc sni) (fun r es5 h5 => ?_)
    obtain ⟨rfl, rfl⟩ := h5
    refine ⟨fun _ => ?_, fun e h => by cases h⟩
    have := ConnTrace.last (⟨R1, C, R2, es3, req, _, w, .ok out, rfl, hR1, hH, hR2, hC, hw, hrw, h3,
      fun h => by cases h⟩ : Exchange cx ch sc sni pend rest.data.toList false _)
    simpa using this

theorem ct_close {cx : Shell.Ctx} {ch : Chan} {sc : Bytes} {sni : Option Bytes} {pend : Bytes}
    {D C R : List Ev} (hD : DataReads ch D) (hH : HeadReads (bodyLimit cx.http) ch pend D)
    (hC : ContinueOK ch (pend ++ rxData ch D) C)
    (hR : ReadsEnd ch R) :
    ConnTrace cx ch sc sni pend (D ++ (C ++ (R ++ [.close ch]))) := by
  simpa using @ConnTrace.close cx ch sc sni pend D C R hD hH hC hR

theorem ct_refuse {cx : Shell.Ctx} {ch : Chan} {sc : Bytes} {sni : Option Bytes} {pend : Bytes}
    {D C R : List Ev} (hD : DataReads ch D) (hH : HeadReads (bodyLimit cx.http) ch pend D)
    (hC : ContinueOK ch (pend ++ rxData ch D) C)
    (hR : DataReads ch R)
    {b : ByteArray} {code : Nat} {fs : List (Bytes × Bytes)} {bd : Bytes}
    (htx : txData ch [.send ch b] = renderHead code fs ++ bd) (hh : HeadOk true fs false) :
    ConnTrace cx ch sc sni pend (D ++ (C ++ (R ++ (.send ch b :: [.close ch])))) := by
  simpa using @ConnTrace.refuse cx ch sc sni pend D C R [.send ch b] hD hH hC hR
    (sends_one ch b) ⟨code, fs, bd, htx, hh⟩

theorem bodyStep_shape {ch : Chan} {s : ConnStep} {r : Except IO.Error ConnStep} {es : List Ev}
    {buf : ByteArray} {mb : Nat} (hs : s = connStep buf 0 mb)
    (h : (es = [] ∧ r = .ok s ∧ ∀ req need, s ≠ .readBody req need) ∨
        ∃ req need, s = .readBody req need ∧ ∃ C R, es = C ++ R ∧
          (C = [] ∨ (req.wants100Continue = true ∧ C = [continueEv ch])) ∧ ReadsEnd ch R ∧
          ∀ s', r = .ok s' → s' = .readBody req need ∨ (DataReads ch R ∧ ∃ line body rest,
            s' = .serve req line body rest ∧ ∃ w, buf.data.toList ++ rxData ch R = w ++ rest.data.toList ∧
              RequestWire req body.data.toList w)) :
    ∃ C R, es = C ++ R ∧ ContinueOK ch buf.data.toList C ∧ ReadsEnd ch R := by
  rcases h with ⟨rfl, -, -⟩ | ⟨req, need, rfl, C, R, rfl, hC, hR, -⟩
  · exact ⟨[], [], rfl, .inl rfl, readsEnd_nil ch⟩
  · refine ⟨C, R, rfl, hC.imp_right (fun h => ⟨h.2, req, h.1, ?_⟩), hR⟩
    obtain ⟨bs, hf, -⟩ := connStep_readBody_inv buf 0 mb req need hs.symm
    obtain ⟨he, -, -, hp, -⟩ := frame_needBody_facts buf 0 mb req bs hf
    exact ⟨_, _, by rw [← ba_extract_toList]; exact hp⟩

/-- A chunked request's head was read. -/
theorem chunked_headIn {buf : ByteArray} {mb : Nat} {req : Request} {line : Bytes} {piece : ByteArray}
    (h : connStep buf 0 mb = .chunked req line piece) : HeadIn buf.data.toList req := by
  obtain ⟨hs, he, bs, hfr, -⟩ := (connStep_spec buf 0 mb).2.2.2.1 req line piece h
  obtain ⟨-, -, -, hp, -⟩ := frame_chunked buf 0 mb req hs he bs hfr
  exact ⟨hs, he, hp⟩

/-- **The connection loop.** Whatever the world, `connLoop` from the bytes `buf` leaves a
`ConnTrace` (once closed). -/
theorem sat_connLoop (cx : Shell.Ctx) (ch : Chan) (hc : ClientCh ch) (sc : Bytes)
    (sni : Option Bytes) :
    ∀ fuel buf first, Sat (connLoop (mops S) cx (mLink ch sc sni) fuel buf first)
      (LoopTrace cx ch sc sni buf.data.toList) := by
  intro fuel
  induction fuel with
  | zero =>
    intro buf first
    unfold connLoop
    refine Sat.mono (sat_closeConn ch sc sni) (fun r es h => ?_)
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨fun _ => by simpa using @ct_close cx ch sc sni (buf.data.toList) _ _ _ (dataReads_nil ch) (headReads_nil _ _ _) (.inl rfl) (readsEnd_nil ch),
      fun e h => by cases h⟩
  | succ n ih =>
    intro buf first
    unfold connLoop
    dsimp only
    refine Sat.bind (sat_monoMs S) (fun t es0 h0 => ?_)
      (fun e es0 h0 => by obtain ⟨_, t, ht⟩ := h0; cases ht)
    obtain ⟨rfl, -⟩ := h0
    refine Sat.bind (sat_limit ch sc sni _) (fun _ esA hA => ?_) (fun e esA hA => by cases hA.2)
    obtain ⟨rfl, -⟩ := hA
    refine Sat.bind (sat_readStep S ch sc sni _ _ cx.fuel buf 0 (noEndBefore_zero buf))
      (fun res es1 h1 => ?_) (fun e es1 h1 => ⟨fun h => (by cases h), fun e' _ => by
        simpa using @ct_close cx ch sc sni (buf.data.toList) _ _ _
          (dataReads_nil ch) (headReads_nil _ _ _) (.inl rfl) h1.1⟩)
    refine Sat.bind (sat_limit ch sc sni 0) (fun _ esB hB => ?_) (fun e esB hB => by cases hB.2)
    obtain ⟨rfl, -⟩ := hB
    obtain ⟨hR1, hv1⟩ := h1
    rcases res with _ | ⟨buf', s⟩
    · dsimp only
      refine Sat.mono (sat_closeConn ch sc sni) (fun r es h => ?_)
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨fun _ => by simpa using @ct_close cx ch sc sni (buf.data.toList) _ _ _ (dataReads_nil ch) (headReads_nil _ _ _) (.inl rfl) hR1, fun e h => by cases h⟩
    dsimp only
    obtain ⟨hb, hd1, hs, hnr, hH1⟩ := hv1 _ rfl buf' s rfl
    have hb' : ∀ R, buf.data.toList ++ rxData ch (es1 ++ R) = buf'.data.toList ++ rxData ch R := by
      intro R; rw [rxData_append, ← List.append_assoc, ← hb]
    have hco : ∀ C, ContinueOK ch buf'.data.toList C →
        ContinueOK ch (buf.data.toList ++ rxData ch es1) C := fun C h => by rwa [← hb]
    refine Sat.bind (sat_bodyStep ch sc sni _ cx.fuel buf' s hs) (fun s' es2 h2 => ?_)
      (fun e es2 h2 => ⟨fun h => (by cases h), fun e' _ => by
        obtain ⟨C, R, rfl, hC, hR⟩ := bodyStep_shape hs h2
        simpa using @ct_close cx ch sc sni (buf.data.toList) _ _ _ hd1 hH1 (hco _ hC) hR⟩)
    obtain ⟨C2, R2, hes2, hC2, hR2⟩ := bodyStep_shape hs h2
    have hclose : Sat (closeConn (mLink ch sc sni))
        (fun r es => LoopTrace cx ch sc sni buf.data.toList r ([] ++ ([] ++ (es1 ++ ([] ++ (es2 ++ es)))))) := by
      refine Sat.mono (sat_closeConn ch sc sni) (fun r es h => ?_)
      obtain ⟨rfl, rfl⟩ := h
      subst hes2
      exact ⟨fun _ => by simpa using @ct_close cx ch sc sni (buf.data.toList) _ _ _ hd1 hH1 (hco _ hC2) hR2, fun e h => by cases h⟩
    cases s' with
    | serve req line body rest =>
      dsimp only
      have : ∃ C R, es2 = C ++ R ∧ DataReads ch R ∧
          (C = [] ∨ (req.wants100Continue = true ∧ C = [continueEv ch])) ∧
          ∃ w, buf.data.toList ++ rxData ch (es1 ++ R) = w ++ rest.data.toList ∧
            RequestWire req body.data.toList w := by
        rcases h2 with ⟨rfl, hss, -⟩ | ⟨req0, need, hs0, C, R, rfl, hC, hR, hv⟩
        · cases hss
          obtain ⟨w, hw, hrw⟩ := connStep_serve_wire buf' 0 _ req line body rest hs.symm
          exact ⟨[], [], rfl, dataReads_nil ch, .inl rfl, w, by rw [hb']; simpa [rxData] using hw, hrw⟩
        · rcases hv _ rfl with h | ⟨hdR, line', body', rest', h, w, hw, hrw⟩
          · cases h
          · cases h
            exact ⟨C, R, rfl, hdR, hC, w, by rw [hb']; exact hw, hrw⟩
      obtain ⟨C, R, rfl, hdR, hC, w, hw, hrw⟩ := this
      exact Sat.mono (sat_exchange_rest S cx ch hc sc sni n ih _ es1 C R req line body rest w hd1 hH1 hdR hC
        hw hrw) (fun r es h => by simpa using h)
    | chunked req line piece =>
      dsimp only
      have hsc : s = .chunked req line piece ∧ es2 = [] := by
        rcases h2 with ⟨rfl, hss, -⟩ | ⟨req0, need, hs0, C, R, rfl, hC, hR, hv⟩
        · cases hss; exact ⟨rfl, rfl⟩
        · rcases hv _ rfl with h | ⟨_, _, _, _, h, _⟩ <;> cases h
      obtain ⟨rfl, rfl⟩ := hsc
      refine Sat.bind (sat_readChunked ch sc sni _ cx.fuel _ .start 0 .empty piece) (fun cr es3 h3 => ?_)
        (fun e es3 h3 => ⟨fun h => (by cases h), fun e' _ => by
          obtain ⟨C, R, rfl, hC, hR, -, -⟩ := h3
          simpa using @ct_close cx ch sc sni (buf.data.toList) _ _ _ hd1 hH1
            (hco _ (hC.imp_right (fun h => ⟨h.2, req, h.1, chunked_headIn hs.symm⟩))) hR⟩)
      obtain ⟨C, R, rfl, hC, hR, hok, hrf⟩ := h3
      cases cr with
      | ok body rest =>
        dsimp only
        obtain ⟨hdR, used, out, hf, hdrop, hbody⟩ := hok body rest rfl
        obtain ⟨w, hw, hrw⟩ := chunked_wire_feed buf' _ req line piece hs.symm (rxData ch R) used out
          rest hf hdrop
        have hbody' : body.data.toList = out := by simpa using hbody
        refine Sat.mono (sat_exchange_rest S cx ch hc sc sni n ih _ es1 C R req line body rest w hd1 hH1 hdR
          hC (by rw [hb']; exact hw) (hbody' ▸ hrw)) (fun r es h => by simpa using h)
      | refused code =>
        dsimp only
        have hdR := hrf code rfl
        refine Sat.bind (sat_sendErrorPage S ch sc sni cx _ code true) (fun out es4 h4 => ?_)
          (fun e es4 h4 => ⟨fun h => (by cases h), fun e' _ => by
            obtain ⟨-, ⟨b, rfl⟩, fs, bd, htx, hh, -⟩ := h4
            simpa using @ct_refuse cx ch sc sni (buf.data.toList) _ _ _ hd1 hH1
              (hco _ (hC.imp_right (fun h => ⟨h.2, req, h.1, chunked_headIn hs.symm⟩))) hdR _ _ _ _ htx hh⟩)
        refine Sat.bind (sat_accessLog S cx line _ out) (fun _ es5 h5 => ?_) (fun e es5 h5 => by cases h5.2)
        obtain ⟨rfl, -⟩ := h5
        refine Sat.mono (sat_closeConn ch sc sni) (fun r es6 h6 => ?_)
        obtain ⟨rfl, rfl⟩ := h6
        obtain ⟨-, ⟨b, rfl⟩, fs, bd, htx, hh, -⟩ := h4
        exact ⟨fun _ => by simpa using @ct_refuse cx ch sc sni (buf.data.toList) _ _ _ hd1 hH1 (hco _ (hC.imp_right (fun h => ⟨h.2, req, h.1, chunked_headIn hs.symm⟩))) hdR _ _ _ _ htx hh, fun e h => by cases h⟩
      | gone =>
        dsimp only
        refine Sat.mono (sat_closeConn ch sc sni) (fun r es h => ?_)
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨fun _ => by simpa using @ct_close cx ch sc sni (buf.data.toList) _ _ _ hd1 hH1 (hco _ (hC.imp_right (fun h => ⟨h.2, req, h.1, chunked_headIn hs.symm⟩))) hR, fun e h => by cases h⟩
    | refuse code headOnly req line =>
      dsimp only
      have : es2 = [] := by
        rcases h2 with ⟨rfl, -, -⟩ | ⟨req0, need, hs0, C, R, rfl, hC, hR, hv⟩
        · rfl
        · rcases hv _ rfl with h | ⟨_, _, _, _, h, _⟩ <;> cases h
      subst this
      refine Sat.bind (sat_sendErrorPage S ch sc sni cx headOnly code true) (fun out es4 h4 => ?_)
        (fun e es4 h4 => ⟨fun h => (by cases h), fun e' _ => by
          obtain ⟨-, ⟨b, rfl⟩, fs, bd, htx, hh, -⟩ := h4
          simpa using @ct_refuse cx ch sc sni (buf.data.toList) _ _ _ hd1 hH1
            (.inl rfl) (dataReads_nil ch) _ _ _ _ htx hh⟩)
      refine Sat.bind (sat_accessLog S cx line _ out) (fun _ es5 h5 => ?_) (fun e es5 h5 => by cases h5.2)
      obtain ⟨rfl, -⟩ := h5
      refine Sat.mono (sat_closeConn ch sc sni) (fun r es6 h6 => ?_)
      obtain ⟨rfl, rfl⟩ := h6
      obtain ⟨-, ⟨b, rfl⟩, fs, bd, htx, hh, -⟩ := h4
      exact ⟨fun _ => by simpa using @ct_refuse cx ch sc sni (buf.data.toList) _ _ _ hd1 hH1 (.inl rfl) (dataReads_nil ch) _ _ _ _ htx hh,
        fun e h => by cases h⟩
    | readHead k =>
      dsimp only
      exact hclose
    | readBody req need =>
      dsimp only
      exact hclose

/-! ## A whole connection -/

theorem sat_mAccept :
    Sat mAccept (fun r es => es = [] ∧ ((∃ sni, r = .ok (.tls (mLink .tls b!"https" sni))) ∨
      r = .ok .plain ∨ r = .ok .failed ∨ ∃ e, r = .error e)) := by
  intro w hw
  show Inv (mAccept w).2 ∧ ∃ es, (mAccept w).2.tr = w.tr ++ es ∧ es = [] ∧
    ((∃ sni, (mAccept w).1 = .ok (.tls (mLink .tls b!"https" sni))) ∨
      (mAccept w).1 = .ok .plain ∨ (mAccept w).1 = .ok .failed ∨ ∃ e, (mAccept w).1 = .error e)
  unfold mAccept
  simp only [mk, ExceptT.mk]
  split
  · exact ⟨hw, [], by simp, rfl, .inl ⟨_, rfl⟩⟩
  · exact ⟨hw, [], by simp, rfl, .inr (.inl rfl)⟩
  · exact ⟨hw, [], by simp, rfl, .inr (.inr (.inl rfl))⟩
  · exact ⟨hw, [], by simp, rfl, .inr (.inr (.inr ⟨_, rfl⟩))⟩

/-- **A plain connection** (`listen` without `ssl`): whatever the world, what `serveConn` does is
a `ConnTrace` on the client channel from no bytes, and it never fails. -/
theorem sat_serveConn_plain (cx : Shell.Ctx) :
    Sat (serveConn (mops S) cx false clientLink mAccept)
      (fun r es => r = .ok () ∧ ConnTrace cx .client b!"http" none [] es) := by
  unfold serveConn
  simp only [Bool.not_false, ite_true]
  refine Sat.tryCatch (sat_connLoop S cx .client (fun i h => by cases h) b!"http" none _ _ _)
    (fun a es h => ⟨rfl, h.1 rfl⟩) (fun e es h => ?_)
  refine Sat.mono (sat_closeConn .client b!"http" none) (fun r es2 h2 => ?_)
  obtain ⟨rfl, rfl⟩ := h2
  exact ⟨rfl, h.2 e rfl⟩

/-- nginx's answer to plain HTTP on a TLS port, as written. -/
def PlainOnTls (cx : Shell.Ctx) (b : ByteArray) : Prop :=
  ∃ t, b.data.toList = simpleWire false 400 (baseHeaders cx.http.serverTokens (httpDate t))
    b!"text/html" (plainOnTlsPage cx.http.serverTokens) [connHeader false]

/-- **A TLS connection** (`listen … ssl`): after a handshake, everything happens on the TLS
channel as a `ConnTrace` from no bytes (nothing on the plain socket); a plain-HTTP client gets
nginx's 400 page and the close; a failed handshake is closed. It never fails. -/
theorem sat_serveConn_tls (cx : Shell.Ctx) :
    Sat (serveConn (mops S) cx true clientLink mAccept)
      (fun r es => r = .ok () ∧
        ((∃ sni, ConnTrace cx .tls b!"https" sni [] es) ∨
         (∃ b, es = [.send .client b, .close .client] ∧ PlainOnTls cx b) ∨
         es = [.close .client])) := by
  unfold serveConn
  simp only [Bool.not_true]
  refine Sat.tryCatch (Q1 := fun r es => (r = .ok () ∧
        ((∃ sni, ConnTrace cx .tls b!"https" sni [] es) ∨
         (∃ b, es = [.send .client b, .close .client] ∧ PlainOnTls cx b) ∨
         es = [.close .client])) ∨
        ((∃ e, r = .error e) ∧ (es = [] ∨ ∃ b, es = [.send .client b] ∧ PlainOnTls cx b))) ?_
    (fun a es h => ?_) (fun e es h => ?_)
  · refine Sat.bind sat_mAccept (fun a es1 h1 => ?_) (fun e es1 h1 => .inr ⟨⟨e, rfl⟩, .inl h1.1⟩)
    obtain ⟨rfl, ha⟩ := h1
    rcases ha with ⟨sni, h⟩ | h | h | ⟨e, h⟩ <;> cases h
    · dsimp only
      refine Sat.tryCatch (sat_connLoop S cx .tls (fun i h => by cases h) b!"https" sni _ _ _)
        (fun a es h => .inl ⟨rfl, .inl ⟨sni, by simpa using h.1 rfl⟩⟩) (fun e es h => ?_)
      refine Sat.mono (sat_closeConn .tls b!"https" sni) (fun r es2 h2 => ?_)
      obtain ⟨rfl, rfl⟩ := h2
      exact .inl ⟨rfl, .inl ⟨sni, by simpa using h.2 e rfl⟩⟩
    · dsimp only
      unfold sendFinalSimple plainOnTlsFinal
      dsimp only
      refine Sat.bind (sat_sendSimple_bytes S .client b!"http" none cx false false 400 _ _ [])
        (fun out es2 h2 => ?_) (fun e es2 h2 => ?_)
      · obtain ⟨t, rfl⟩ := h2
        refine Sat.bind (sat_accessLog S cx [] none out) (fun _ es3 h3 => ?_)
          (fun e es3 h3 => by cases h3.2)
        obtain ⟨rfl, -⟩ := h3
        refine Sat.mono (sat_closeConn .client b!"http" none) (fun r es4 h4 => ?_)
        obtain ⟨rfl, rfl⟩ := h4
        exact .inl ⟨rfl, .inr (.inl ⟨_, by simp; rfl, t, by simp [bytesOf_toList]⟩)⟩
      · obtain ⟨t, rfl⟩ := h2
        exact .inr ⟨⟨e, rfl⟩, .inr ⟨_, rfl, t, by simp [bytesOf_toList]⟩⟩
    · dsimp only
      exact Sat.mono (sat_closeConn .client b!"http" none) (fun r es h => by
        obtain ⟨rfl, rfl⟩ := h; exact .inl ⟨rfl, .inr (.inr rfl)⟩)
  · rcases h with h | ⟨⟨e, he⟩, _⟩
    · exact h
    · cases he
  · rcases h with ⟨h, _⟩ | ⟨-, hes⟩
    · cases h
    · refine Sat.mono (sat_closeConn .client b!"http" none) (fun r es2 h2 => ?_)
      obtain ⟨rfl, rfl⟩ := h2
      rcases hes with rfl | ⟨b, rfl, hb⟩
      · exact ⟨rfl, .inr (.inr rfl)⟩
      · exact ⟨rfl, .inr (.inl ⟨b, rfl, hb⟩)⟩

/-! ## Consequences: one close, at the end; a failed read closes at once -/

/-- No close of `ch`, and every read of `ch` returned data. -/
def Clean (ch : Chan) (es : List Ev) : Prop :=
  ∀ e ∈ es, e ≠ .close ch ∧ ∀ x, e = .recv ch x → ∃ d, x = .data d

theorem clean_append {ch : Chan} {a b : List Ev} (ha : Clean ch a) (hb : Clean ch b) :
    Clean ch (a ++ b) := by
  intro e he
  rcases List.mem_append.mp he with h | h
  · exact ha e h
  · exact hb e h

theorem clean_dataReads {ch : Chan} {es : List Ev} (h : DataReads ch es) : Clean ch es := by
  intro e he
  obtain ⟨d, rfl⟩ := h e he
  exact ⟨fun h => (by cases h), fun x hx => by cases hx; exact ⟨d, rfl⟩⟩

theorem clean_noIn {ch : Chan} {es : List Ev} (h : NoIn ch es) : Clean ch es := by
  intro e he
  exact ⟨(h e he).2, fun x hx => absurd hx ((h e he).1 x)⟩

theorem clean_continue {ch : Chan} {b : Bytes} {C : List Ev} (h : ContinueOK ch b C) : Clean ch C := by
  rcases h with rfl | ⟨rfl, -⟩
  · intro e he; simp at he
  · exact clean_noIn (sends_noIn (sends_one ch _))

theorem exchange_clean {cx : Shell.Ctx} {ch : Chan} {sc : Bytes} {sni : Option Bytes}
    {p p' : Bytes} {k : Bool} {E : List Ev} (h : Exchange cx ch sc sni p p' k E) : Clean ch E := by
  obtain ⟨R1, C, R2, A, req, body, w, r, rfl, hR1, -, hR2, hC, -, -, ⟨hA, -⟩, -⟩ := h
  refine clean_append (clean_append (clean_append (clean_dataReads hR1) ?_) (clean_dataReads hR2))
    (clean_noIn hA.1)
  rcases hC with rfl | ⟨-, rfl⟩
  · intro e he; simp at he
  · exact clean_noIn (sends_noIn (sends_one ch _))

/-- **A connection closes exactly once, last; a failed read closes it at once.** Every
`ConnTrace` is events that neither close the connection nor read anything but data, then at most
one read that did not return data (a timeout, the peer closing, an error), then the close. -/
theorem connTrace_end {cx : Shell.Ctx} {ch : Chan} {sc : Bytes} {sni : Option Bytes} {p : Bytes}
    {es : List Ev} (h : ConnTrace cx ch sc sni p es) :
    ∃ es' L, es = es' ++ L ++ [.close ch] ∧ Clean ch es' ∧
      (L = [] ∨ ∃ x, L = [.recv ch x] ∧ ∀ d, x ≠ .data d) := by
  induction h with
  | @close pend D C R hD _ hC hR =>
    obtain ⟨D', L, rfl, hD', hL⟩ := hR
    refine ⟨D ++ C ++ D', L, by simp, ?_, hL⟩
    exact clean_append (clean_append (clean_dataReads hD)
      (by rcases hC with rfl | ⟨rfl, -⟩
          · intro e he; simp at he
          · exact clean_noIn (sends_noIn (sends_one ch _)))) (clean_dataReads hD')
  | @refuse pend D C R A hD _ hC hR hA _ =>
    refine ⟨D ++ C ++ R ++ A, [], by simp, ?_, .inl rfl⟩
    exact clean_append (clean_append (clean_append (clean_dataReads hD)
      (by rcases hC with rfl | ⟨rfl, -⟩
          · intro e he; simp at he
          · exact clean_noIn (sends_noIn (sends_one ch _)))) (clean_dataReads hR))
      (clean_noIn (sends_noIn hA))
  | @keep pend pend' E rest hE _ ih =>
    obtain ⟨es', L, rfl, hc, hL⟩ := ih
    exact ⟨E ++ es', L, by simp, clean_append (exchange_clean hE) hc, hL⟩
  | @last pend pend' E hE =>
    exact ⟨E, [], by simp, exchange_clean hE, .inl rfl⟩

/-! ## File bytes: what is sent is the file's range -/

theorem run_mRead (w : World) (d : ByteArray) (hd : S.files w.rfile = some d) (n : Nat) :
    run (mRead S n) w =
      (.ok (d.extract w.rpos (w.rpos + n)), { w with rpos := w.rpos + (d.extract w.rpos (w.rpos + n)).size }) := by
  unfold mRead; rw [run_mk]; simp only [hd]

theorem run_bind_of_ok {α β : Type} (x : M α) (f : α → M β) (w w' : World) (a : α)
    (h : run x w = (.ok a, w')) : run (x >>= f) w = run (f a) w' := by
  rw [run_bind, h]

theorem run_mSend (ch : Chan) (b : ByteArray) (w : World) :
    run (mSend ch b) w = (if w.wfail.headD false then .error (IO.userError "write failed") else .ok (),
      { w with wfail := w.wfail.tail, tr := w.tr ++ [.send ch b] }) := by
  unfold mSend; rw [run_mk]; rfl

theorem run_skipFile (d : ByteArray) :
    ∀ fuel left (w : World), S.files w.rfile = some d → w.rpos ≤ d.size → left < fuel →
      run (skipFile ({ read := mRead S } : FileH M) fuel left) w =
        (.ok (), { w with rpos := min (w.rpos + left) d.size })
  | 0, left, w, _, _, hl => absurd hl (Nat.not_lt_zero _)
  | n + 1, left, w, hd, hp, hl => by
    unfold skipFile
    by_cases h0 : left = 0
    · rw [if_pos h0, run_pure]; subst h0
      rw [Nat.add_zero, Nat.min_eq_left hp]
    · rw [if_neg h0, run_bind]
      dsimp only
      rw [run_mRead S w d hd]
      dsimp only
      have hsz := @ByteArray.size_extract d w.rpos (w.rpos + min left 1048576)
      generalize d.extract w.rpos (w.rpos + min left 1048576) = c at hsz ⊢
      by_cases he : c.isEmpty = true
      · rw [if_pos he, run_pure]
        have : c.size = 0 := by simpa [ByteArray.isEmpty] using he
        have hmin : min (w.rpos + left) d.size = w.rpos + 0 := by omega
        rw [this, hmin]
      · rw [if_neg he]
        have hne : c.size ≠ 0 := by
          intro h; exact he (by simp [ByteArray.isEmpty, h])
        refine (run_skipFile d n (left - c.size) { w with rpos := w.rpos + c.size } hd
          (show w.rpos + c.size ≤ d.size by omega) (by omega)).trans ?_
        show (Except.ok (), { w with rpos := min (w.rpos + c.size + (left - c.size)) d.size }) =
          (Except.ok (), { w with rpos := min (w.rpos + left) d.size })
        rw [show w.rpos + c.size + (left - c.size) = w.rpos + left by omega]

theorem txData_send (ch : Chan) (b : ByteArray) : txData ch [.send ch b] = b.data.toList := by
  simp [txData]

theorem run_sendPieces (ch : Chan) (sc : Bytes) (sni : Option Bytes) (d : ByteArray) :
    ∀ fuel left (w : World), S.files w.rfile = some d → w.rpos ≤ d.size → left < fuel →
      ∃ es, (run (sendPieces (mLink ch sc sni) ({ read := mRead S } : FileH M) fuel left) w).2.tr =
          w.tr ++ es ∧ Sends ch es ∧
        txData ch es <+: (d.data.toList.drop w.rpos).take left ∧
        ∀ v, (run (sendPieces (mLink ch sc sni) ({ read := mRead S } : FileH M) fuel left) w).1 = .ok v →
          txData ch es = (d.data.toList.drop w.rpos).take left ∧ v = left - min left (d.size - w.rpos)
  | 0, left, w, _, _, hl => absurd hl (Nat.not_lt_zero _)
  | n + 1, left, w, hd, hp, hl => by
    unfold sendPieces
    by_cases h0 : left = 0
    · rw [if_pos h0, run_pure]; subst h0
      exact ⟨[], by simp, sends_nil ch, by simp [txData], fun v hv => by cases hv; simp [txData]⟩
    · rw [if_neg h0, run_bind]
      dsimp only
      rw [run_mRead S w d hd]
      dsimp only
      have hsz := @ByteArray.size_extract d w.rpos (w.rpos + min left 262144)
      have hcl0 := ba_extract_toList d w.rpos (w.rpos + min left 262144)
      generalize d.extract w.rpos (w.rpos + min left 262144) = c at hsz hcl0 ⊢
      by_cases he : c.isEmpty = true
      · rw [if_pos he, run_pure]
        have h0' : c.size = 0 := by simpa [ByteArray.isEmpty] using he
        have hge : d.size ≤ w.rpos := by omega
        have hdrop : d.data.toList.drop w.rpos = [] := by
          apply List.drop_eq_nil_of_le; simp; omega
        exact ⟨[], by simp, sends_nil ch, by simp [txData, hdrop],
          fun v hv => by cases hv; refine ⟨by simp [txData, hdrop], by omega⟩⟩
      · rw [if_neg he]
        have hne : c.size ≠ 0 := by
          intro h; exact he (by simp [ByteArray.isEmpty, h])
        have hcs : c.size ≤ left := by
          rw [hsz]
          have := Nat.min_le_left (w.rpos + min left 262144) d.size
          have := Nat.min_le_left left 262144
          omega
        have hcs2 : w.rpos + c.size ≤ d.size := by
          rw [hsz]; have := Nat.min_le_right (w.rpos + min left 262144) d.size; omega
        have hle : ¬ c.size > left := by omega
        rw [if_neg hle, run_bind, show (mLink ch sc sni).send c = mSend ch c from rfl, run_mSend]
        have hcl : c.data.toList = (d.data.toList.drop w.rpos).take c.size := by
          rw [hcl0, List.extract_eq_drop_take, List.take_eq_take_iff]
          simp only [List.length_drop, Array.length_toList, ByteArray.size_data]
          rw [hsz]
          have := Nat.min_le_left (w.rpos + min left 262144) d.size
          have := Nat.min_le_right (w.rpos + min left 262144) d.size
          omega
        by_cases hf : w.wfail.headD false = true
        · simp only [hf, if_true]
          refine ⟨[.send ch c], by simp, sends_one ch c, ?_, fun v hv => by cases hv⟩
          rw [txData_send, hcl]
          exact List.take_prefix_take_left (by omega)
        · simp only [hf, if_false, Bool.false_eq_true]
          obtain ⟨es, htr, hS, hpre, hok⟩ := run_sendPieces ch sc sni d n (left - c.size)
            { w with rpos := w.rpos + c.size, wfail := w.wfail.tail, tr := w.tr ++ [.send ch c] }
            hd hcs2 (by omega)
          have hsplit : (d.data.toList.drop w.rpos).take left =
              (d.data.toList.drop w.rpos).take c.size ++
                (d.data.toList.drop (w.rpos + c.size)).take (left - c.size) := by
            rw [← List.drop_drop, ← List.take_add]; congr 1; omega
          refine ⟨.send ch c :: es, htr.trans (by simp), ?_, ?_, ?_⟩
          · intro e he
            rcases List.mem_cons.mp he with rfl | he
            · exact ⟨c, rfl⟩
            · exact hS e he
          · rw [hsplit, show (Ev.send ch c :: es) = [.send ch c] ++ es from rfl, txData_append,
              txData_send, hcl]
            exact (List.prefix_append_right_inj _).mpr hpre
          · intro v hv
            obtain ⟨h1, h2⟩ := hok v hv
            refine ⟨?_, ?_⟩
            · rw [hsplit, show (Ev.send ch c :: es) = [.send ch c] ++ es from rfl, txData_append,
                txData_send, hcl, h1]
            · rw [h2]
              show left - c.size - min (left - c.size) (d.size - (w.rpos + c.size)) =
                left - min left (d.size - w.rpos)
              omega

/-- **A file range is sent as it is in the file.** `sendFileRange` of an existing file `d`, from
`off`, `len` bytes: everything it sends goes to the connection, is a prefix of the file's bytes
`off … off+len` (cut at the file's end), and when it returns, it has sent exactly those bytes and
returns their number. (The model's file is fixed for the whole connection: `Snap`.) -/
theorem sendFileRange_bytes (ch : Chan) (sc : Bytes) (sni : Option Bytes) (path : String)
    (off len : Nat) (d : ByteArray) (hd : S.files path = some d) (w : World) :
    ∃ es, (run (sendFileRange (mops S) (mLink ch sc sni) path off len) w).2.tr = w.tr ++ es ∧
      Sends ch es ∧ txData ch es <+: (d.data.toList.drop off).take len ∧
      ∀ n, (run (sendFileRange (mops S) (mLink ch sc sni) path off len) w).1 = .ok n →
        txData ch es = (d.data.toList.drop off).take len ∧ n = min len (d.size - off) := by
  have hdrop : d.data.toList.drop (min off d.size) = d.data.toList.drop off := by
    by_cases h : off ≤ d.size
    · rw [Nat.min_eq_left h]
    · rw [Nat.min_eq_right (by omega), List.drop_eq_nil_of_le (by simp),
        List.drop_eq_nil_of_le (by simp; omega)]
  have hOpen : run ((mops S).openFile path) w =
      (.ok ({ read := mRead S } : FileH M), { w with rfile := path, rpos := 0 }) := by
    show run (mOpen S path) w = _
    unfold mOpen; rw [run_mk]; simp only [hd]
  have hSkip := run_skipFile S d (off + 1) off { w with rfile := path, rpos := 0 } hd (by simp) (by omega)
  obtain ⟨es, htr, hS, hpre, hok⟩ := run_sendPieces S ch sc sni d (len + 1) len
    { ({ w with rfile := path, rpos := 0 } : World) with
      rpos := min (({ w with rfile := path, rpos := 0 } : World).rpos + off) d.size } hd
    (Nat.min_le_right _ _) (by omega)
  unfold sendFileRange
  rw [run_bind_of_ok _ _ _ _ _ hOpen]
  rw [run_bind_of_ok _ _ _ _ _ hSkip, run_bind]
  revert htr hok
  generalize run (sendPieces (mLink ch sc sni) ({ read := mRead S } : FileH M) (len + 1) len)
    { ({ w with rfile := path, rpos := 0 } : World) with
      rpos := min (({ w with rfile := path, rpos := 0 } : World).rpos + off) d.size } = R
  intro htr hok
  simp only [Nat.zero_add] at hpre hok
  rw [hdrop] at hpre hok
  refine ⟨es, ?_, hS, hpre, ?_⟩
  · rcases R with ⟨r, w'⟩
    cases r <;> simpa [run_pure] using htr
  · intro n hn
    rcases R with ⟨r, w'⟩
    cases r with
    | error e => simp [run_pure] at hn
    | ok v =>
      simp only [run_pure, Except.ok.injEq] at hn
      obtain ⟨h1, h2⟩ := hok v rfl
      refine ⟨h1, ?_⟩
      rw [← hn, h2]; omega

/-! ## Multipart answers: the parts are the file's bytes -/

theorem run_readPieces (d : ByteArray) :
    ∀ fuel left acc (w : World), S.files w.rfile = some d → w.rpos ≤ d.size → left < fuel →
      ∃ r, run (readPieces ({ read := mRead S } : FileH M) fuel left acc) w =
          (.ok r, { w with rpos := min (w.rpos + left) d.size }) ∧
        r.data.toList = acc.data.toList ++ (d.data.toList.drop w.rpos).take left
  | 0, left, acc, w, _, _, hl => absurd hl (Nat.not_lt_zero _)
  | n + 1, left, acc, w, hd, hp, hl => by
    unfold readPieces
    by_cases h0 : left = 0
    · rw [if_pos h0, run_pure]; subst h0
      exact ⟨acc, by rw [Nat.add_zero, Nat.min_eq_left hp], by simp⟩
    · rw [if_neg h0, run_bind]
      dsimp only
      rw [run_mRead S w d hd]
      dsimp only
      have hsz := @ByteArray.size_extract d w.rpos (w.rpos + min left 262144)
      have hcl0 := ba_extract_toList d w.rpos (w.rpos + min left 262144)
      generalize d.extract w.rpos (w.rpos + min left 262144) = c at hsz hcl0 ⊢
      by_cases he : c.isEmpty = true
      · rw [if_pos he, run_pure]
        have h0' : c.size = 0 := by simpa [ByteArray.isEmpty] using he
        have hge : d.size ≤ w.rpos := by omega
        have hdrop : d.data.toList.drop w.rpos = [] := by
          apply List.drop_eq_nil_of_le; simp; omega
        have hmin : min (w.rpos + left) d.size = w.rpos + c.size := by omega
        exact ⟨acc, by rw [hmin], by simp [hdrop]⟩
      · rw [if_neg he]
        have hcs : c.size ≤ left := by
          rw [hsz]
          have := Nat.min_le_left (w.rpos + min left 262144) d.size
          have := Nat.min_le_left left 262144
          omega
        have hcs2 : w.rpos + c.size ≤ d.size := by
          rw [hsz]; have := Nat.min_le_right (w.rpos + min left 262144) d.size; omega
        have hne : c.size ≠ 0 := by
          intro h; exact he (by simp [ByteArray.isEmpty, h])
        have hle : ¬ c.size > left := by omega
        rw [if_neg hle]
        have hcl : c.data.toList = (d.data.toList.drop w.rpos).take c.size := by
          rw [hcl0, List.extract_eq_drop_take, List.take_eq_take_iff]
          simp only [List.length_drop, Array.length_toList, ByteArray.size_data]
          rw [hsz]
          have := Nat.min_le_left (w.rpos + min left 262144) d.size
          have := Nat.min_le_right (w.rpos + min left 262144) d.size
          omega
        obtain ⟨r, hr, hrd⟩ := run_readPieces d n (left - c.size) (acc ++ c)
          { w with rpos := w.rpos + c.size } hd hcs2 (by omega)
        refine ⟨r, hr.trans ?_, ?_⟩
        · show (Except.ok r, { w with rpos := min (w.rpos + c.size + (left - c.size)) d.size }) =
            (Except.ok r, { w with rpos := min (w.rpos + left) d.size })
          rw [show w.rpos + c.size + (left - c.size) = w.rpos + left by omega]
        · have hsplit : (d.data.toList.drop w.rpos).take left =
              (d.data.toList.drop w.rpos).take c.size ++
                (d.data.toList.drop (w.rpos + c.size)).take (left - c.size) := by
            rw [← List.drop_drop, ← List.take_add]; congr 1; omega
          rw [hrd, hsplit, ba_append_toList, hcl]
          simp

/-- The bytes of the parts `ps` of a file whose bytes are `d`: for each `(first, last)`, bytes
`first` to `last` (cut at the end of the file). -/
def filePartsOf (d : ByteArray) (ps : List (Nat × Nat)) : List Bytes :=
  ps.map fun p => (d.data.toList.drop p.1).take (p.2 + 1 - p.1)

/-- `readFileRange` of an existing file returns exactly bytes `off` to `off + len` of it (cut at
its end), and touches nothing on the network. -/
theorem sat_readFileRange_bytes (path : String) (off len : Nat) (d : ByteArray)
    (hd : S.files path = some d) :
    Sat (readFileRange (mops S) path off len)
      (fun r es => es = [] ∧ ∃ x, r = .ok x ∧ x.data.toList = (d.data.toList.drop off).take len) := by
  intro w hw
  have hdrop : d.data.toList.drop (min off d.size) = d.data.toList.drop off := by
    by_cases h : off ≤ d.size
    · rw [Nat.min_eq_left h]
    · rw [Nat.min_eq_right (by omega), List.drop_eq_nil_of_le (by simp),
        List.drop_eq_nil_of_le (by simp; omega)]
  have hOpen : run ((mops S).openFile path) w =
      (.ok ({ read := mRead S } : FileH M), { w with rfile := path, rpos := 0 }) := by
    show run (mOpen S path) w = _
    unfold mOpen; rw [run_mk]; simp only [hd]
  have hSkip := run_skipFile S d (off + 1) off { w with rfile := path, rpos := 0 } hd (by simp) (by omega)
  obtain ⟨r, hr, hrd⟩ := run_readPieces S d (len + 1) len .empty
    { ({ w with rfile := path, rpos := 0 } : World) with
      rpos := min (({ w with rfile := path, rpos := 0 } : World).rpos + off) d.size } hd
    (Nat.min_le_right _ _) (by omega)
  unfold readFileRange
  rw [run_bind_of_ok _ _ _ _ _ hOpen, run_bind_of_ok _ _ _ _ _ hSkip, hr]
  refine ⟨hw, [], by simp, rfl, r, rfl, ?_⟩
  rw [hrd]
  simp only [Nat.zero_add] at hdrop ⊢
  simp [hdrop]

/-- `readParts` of an existing file returns exactly the parts' bytes (`filePartsOf`). -/
theorem sat_readParts_bytes (path : String) (d : ByteArray) (hd : S.files path = some d) :
    ∀ ps, Sat (readParts (mops S) path ps)
      (fun r es => es = [] ∧ r = .ok (filePartsOf d ps)) := by
  intro ps
  induction ps with
  | nil => exact Sat.pure ⟨rfl, rfl⟩
  | cons p ps ih =>
    obtain ⟨a, b⟩ := p
    unfold readParts
    refine Sat.bind (sat_readFileRange_bytes S path _ _ d hd) (fun x es1 h1 => ?_)
      (fun e es1 h1 => by obtain ⟨_, x, hx, _⟩ := h1; cases hx)
    obtain ⟨rfl, x', hx, hxd⟩ := h1
    cases hx
    refine Sat.bind ih (fun ds es2 h2 => ?_) (fun e es2 h2 => by cases h2.2)
    obtain ⟨rfl, hds⟩ := h2
    cases hds
    exact Sat.pure ⟨rfl, by simp [filePartsOf, hxd]⟩

/-- **A multipart answer is built from the file's bytes.** `sendMultipart` (what the server runs
for a `FilePlan.multipart`, R50) of a file whose bytes are `d`: either `multipartAnswer` of the
parts' bytes of `d` (`filePartsOf`) gave a boundary number, the fields and the body, and the
shell wrote exactly one response, `renderHead 206` of the base fields, those fields, the plan's
fields and `Connection`, followed by the body unless the request is HEAD; or `multipartAnswer` of
those bytes gave nothing (they do not have the parts' lengths: the file is shorter than its
`stat` said) and the shell did what `whole` does. -/
theorem sat_sendMultipart_bytes (ch : Chan) (sc : Bytes) (sni : Option Bytes) (cx : Shell.Ctx)
    (req : Request) (pathS : String) (base : List (Bytes × Bytes)) (mime : Bytes) (fsize : Nat)
    (hs : List (Bytes × Bytes)) (ps : List (Nat × Nat)) (sendBody : Bool) (whole : M Out)
    (W : Except IO.Error Out → List Ev → Prop) (hw : Sat whole W) (d : ByteArray)
    (hd : S.files pathS = some d) :
    Sat (sendMultipart (mops S) cx (mLink ch sc sni) req pathS base mime fsize hs ps sendBody whole)
      (fun r es =>
        (∃ seed k fs body, multipartAnswer seed mime fsize ps (filePartsOf d ps) = some (k, fs, body) ∧
          es = [.send ch (bytesOf (renderHead 206 (base ++ fs ++ hs ++
            [connHeader (keepAfter cx.http.keepaliveTimeout req 206 true)]) ++
            (if sendBody then body else [])))]) ∨
        (∃ seed, multipartAnswer seed mime fsize ps (filePartsOf d ps) = none ∧ W r es)) := by
  unfold sendMultipart
  refine Sat.bind (sat_readParts_bytes S pathS d hd ps) (fun datas es3 h3 => ?_)
    (fun e es3 h3 => by cases h3.2)
  obtain ⟨rfl, hdat⟩ := h3
  cases hdat
  refine Sat.bind (sat_boundarySeq S) (fun seed es4 h4 => ?_)
    (fun e es4 h4 => by obtain ⟨_, k, hk⟩ := h4; cases hk)
  obtain ⟨rfl, -⟩ := h4
  split
  · rename_i k fs mbody hma
    refine Sat.bind (sat_setBoundarySeq S _) (fun _ es5 h5 => ?_) (fun e es5 h5 => by cases h5.2)
    obtain ⟨rfl, -⟩ := h5
    refine Sat.bind (sat_sendB ch sc sni _) (fun _ es6 h6 => ?_) (fun e es6 h6 => ?_)
    · subst h6
      exact Sat.pure (.inl ⟨seed, k, fs, mbody, hma, by simp⟩)
    · subst h6
      exact .inl ⟨seed, k, fs, mbody, hma, by simp⟩
  · rename_i hma
    exact Sat.mono hw (fun r es h => .inr ⟨seed, hma, by simpa using h⟩)

end LeanNginx.Spec
