import LeanNginx.SpecShellConn
import LeanNginx.SpecFeat2

/-!
# The limiter's I/O, run over the model (R67)

`Shell.gated` is what `lnginx` runs for every request: it asks `answerRequest`, and when a hop
has `limit_req`/`limit_conn` limits not decided yet (`Final.limit`) it calls the worker's limiter
(`Ops.limit` with `LimCall.ask`, a clock reading and the gates decided so far), waits the delay
the limiter decided (`pause`), runs the request again with the limiter's gates, and gives the
`limit_conn` places the limiter took back (`LimCall.free`) when everything after the question is
finished, however it ends (`withRelease`: also when it throws).

Over the model, every limiter call and every wait is recorded (`World.lio`, with the reply each
call got from `limTrans`). `LimLog` is the grammar those records follow for one request, and
`gated_limLog` proves that every run of `gated` (every world, every result, exceptions included)
appends exactly such a log:

* every wait follows the question that decided it and lasts exactly the delay that question's
  reply says (none when it is 0);
* every question whose reply took places is matched by exactly one `free` of exactly those places
  (for the same client), after everything the request did after that question (the answer, the
  relay), and before anything of an enclosing question;
* nothing else touches the limiter: the answer (`answerFinal`: files, listings, the proxy and its
  relay) neither calls it nor waits (`answerFinal_noLim`).

`limTrans_times` and `limTrans_run` connect the calls to the pure bounds of R55/R56: the limiter's
clock never goes back, so every sequence of calls of every connection is a sequence of
`LimEvent`s in time order (`limit_req_window` then needs no assumption about the order).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace LeanNginx.Spec

open LeanNginx LeanNginx.Shell LeanNginx.Model LeanNginx.Proofs

variable (S : Snap)

/-! ## Limiter records of a run -/

/-- Run in any world, `x` appends `L` to the limiter records and `P r L` holds of its result. -/
def LSat {α : Type} (x : M α) (P : Except IO.Error α → List LimIO → Prop) : Prop :=
  ∀ w, ∃ L, (run x w).2.lio = w.lio ++ L ∧ P (run x w).1 L

/-- `x` neither calls the limiter nor waits. -/
structure NoLim {α : Type} (x : M α) : Prop where
  lsat : LSat x (fun _ L => L = [])

theorem LSat.mono {α : Type} {x : M α} {P P' : Except IO.Error α → List LimIO → Prop}
    (h : LSat x P) (hp : ∀ r L, P r L → P' r L) : LSat x P' := by
  intro w
  obtain ⟨L, hl, hp'⟩ := h w
  exact ⟨L, hl, hp _ _ hp'⟩

theorem LSat.pure {α : Type} {a : α} {P : Except IO.Error α → List LimIO → Prop} (h : P (.ok a) []) :
    LSat (Pure.pure a : M α) P := fun w => ⟨[], by rw [run_pure]; simp, by rw [run_pure]; exact h⟩

theorem LSat.throw {α : Type} {e : IO.Error} {P : Except IO.Error α → List LimIO → Prop}
    (h : P (.error e) []) : LSat (MonadExcept.throw e : M α) P :=
  fun w => ⟨[], by rw [run_throw]; simp, by rw [run_throw]; exact h⟩

theorem LSat.bind {α β : Type} {x : M α} {f : α → M β} {Q1 : Except IO.Error α → List LimIO → Prop}
    {Q : Except IO.Error β → List LimIO → Prop} (hx : LSat x Q1)
    (hok : ∀ a L1, Q1 (.ok a) L1 → LSat (f a) (fun r L2 => Q r (L1 ++ L2)))
    (herr : ∀ e L1, Q1 (.error e) L1 → Q (.error e) L1) : LSat (x >>= f) Q := by
  intro w
  obtain ⟨L1, hl1, hq1⟩ := hx w
  rw [run_bind]
  rcases hr : run x w with ⟨r, w'⟩
  rw [hr] at hl1 hq1
  cases r with
  | error e => exact ⟨L1, hl1, herr e L1 hq1⟩
  | ok a =>
    obtain ⟨L2, hl2, hq2⟩ := hok a L1 hq1 w'
    exact ⟨L1 ++ L2, by rw [hl2, hl1, List.append_assoc], hq2⟩

theorem LSat.tryCatch {α : Type} {x : M α} {h : IO.Error → M α}
    {Q1 Q : Except IO.Error α → List LimIO → Prop} (hx : LSat x Q1)
    (hok : ∀ a L1, Q1 (.ok a) L1 → Q (.ok a) L1)
    (herr : ∀ e L1, Q1 (.error e) L1 → LSat (h e) (fun r L2 => Q r (L1 ++ L2))) :
    LSat (tryCatch x h) Q := by
  intro w
  obtain ⟨L1, hl1, hq1⟩ := hx w
  rw [run_tryCatch]
  rcases hr : run x w with ⟨r, w'⟩
  rw [hr] at hl1 hq1
  cases r with
  | ok a => exact ⟨L1, hl1, hok a L1 hq1⟩
  | error e =>
    obtain ⟨L2, hl2, hq2⟩ := herr e L1 hq1 w'
    exact ⟨L1 ++ L2, by rw [hl2, hl1, List.append_assoc], hq2⟩

theorem NoLim.pure {α : Type} (a : α) : NoLim (Pure.pure a : M α) := ⟨LSat.pure rfl⟩

theorem NoLim.throw {α : Type} (e : IO.Error) : NoLim (MonadExcept.throw e : M α) := ⟨LSat.throw rfl⟩

theorem NoLim.bind {α β : Type} {x : M α} {f : α → M β} (hx : NoLim x) (hf : ∀ a, NoLim (f a)) :
    NoLim (x >>= f) :=
  ⟨LSat.bind hx.lsat (fun a L1 h1 => LSat.mono (hf a).lsat (fun r L2 h2 => by subst h1; subst h2; rfl))
    (fun e L1 h1 => h1)⟩

theorem NoLim.tryCatch {α : Type} {x : M α} {h : IO.Error → M α} (hx : NoLim x)
    (hh : ∀ e, NoLim (h e)) : NoLim (tryCatch x h) :=
  ⟨LSat.tryCatch hx.lsat (fun a L1 h1 => h1)
    (fun e L1 h1 => LSat.mono (hh e).lsat (fun r L2 h2 => by subst h1; subst h2; rfl))⟩

/-- An effect that leaves the limiter records as they are. -/
theorem NoLim.ofMk {α : Type} {f : World → Except IO.Error α × World} (h : ∀ w, (f w).2.lio = w.lio) :
    NoLim (Model.mk f) := ⟨fun w => ⟨[], by rw [run_mk, h]; simp, rfl⟩⟩

/-- A bind whose first step leaves the records and gives a result with property `R`. -/
theorem NoLim.bindR {α β : Type} {x : M α} {f : α → M β} {R : α → Prop}
    (hx : LSat x (fun r L => L = [] ∧ ∀ a, r = .ok a → R a)) (hf : ∀ a, R a → NoLim (f a)) :
    NoLim (x >>= f) :=
  ⟨LSat.bind hx (fun a L1 h1 => LSat.mono (hf a (h1.2 a rfl)).lsat (fun r L2 h2 => by rw [h1.1, h2]; rfl))
    (fun e L1 h1 => h1.1)⟩

/-! ## The effects other than the limiter's leave its records -/

/-- A connection whose operations leave the limiter records. -/
structure LinkOk (l : Link M) : Prop where
  recv : ∀ n, NoLim (l.recv n)
  send : ∀ b, NoLim (l.send b)
  close : NoLim l.close
  limit : ∀ n, NoLim (l.limit n)

theorem linkOk_mLink (ch : Chan) (sc : Bytes) (sni : Option Bytes) : LinkOk (mLink ch sc sni) where
  recv n := NoLim.ofMk (fun w => by cases ch <;> rfl)
  send b := NoLim.ofMk (fun w => rfl)
  close := NoLim.ofMk (fun w => rfl)
  limit n := NoLim.pure _

theorem noLim_monoMs : NoLim (mops S).monoMs := NoLim.ofMk (fun w => rfl)
theorem noLim_nowSecs : NoLim (mops S).nowSecs := NoLim.ofMk (fun w => rfl)
theorem noLim_dateCache : NoLim (mops S).dateCache := NoLim.ofMk (fun w => rfl)
theorem noLim_setDateCache (p : Int × Bytes) : NoLim ((mops S).setDateCache p) := NoLim.ofMk (fun w => rfl)
theorem noLim_stat (p : Bytes) : NoLim ((mops S).stat p) := NoLim.ofMk (fun w => rfl)
theorem noLim_listDir (p : Bytes) : NoLim ((mops S).listDir p) :=
  NoLim.ofMk (fun w => by show (mList S p w).2.lio = w.lio; unfold mList; simp only [mk, ExceptT.mk]; split <;> rfl)
theorem noLim_whole (p : String) : NoLim (mWhole S p) :=
  NoLim.ofMk (fun w => by split <;> rfl)
theorem noLim_readWhole (p : String) (s : Nat) (t : Int) : NoLim ((mops S).readWhole p s t) :=
  noLim_whole S p
theorem noLim_gzipFile (p : String) (s : Nat) (t : Int) (l : Nat) : NoLim ((mops S).gzipFile p s t l) :=
  NoLim.bind (noLim_whole S p) (fun _ => NoLim.pure _)
theorem noLim_logLine (l : Bytes) : NoLim ((mops S).logLine l) := NoLim.pure _
theorem noLim_warn (s : String) : NoLim ((mops S).warn s) := NoLim.pure _
theorem noLim_boundarySeq : NoLim (mops S).boundarySeq := NoLim.ofMk (fun w => rfl)
theorem noLim_setBoundarySeq (k : Nat) : NoLim ((mops S).setBoundarySeq k) := NoLim.ofMk (fun w => rfl)
theorem noLim_mRead (n : Nat) : NoLim (mRead S n) :=
  NoLim.ofMk (fun w => by split <;> rfl)

theorem lsat_openFile (p : String) :
    LSat ((mops S).openFile p) (fun r L => L = [] ∧ ∀ h, r = .ok h → ∀ n, NoLim (h.read n)) := by
  intro w
  show ∃ L, (mOpen S p w).2.lio = w.lio ++ L ∧ L = [] ∧ ∀ h, (mOpen S p w).1 = .ok h → ∀ n, NoLim (h.read n)
  unfold mOpen
  simp only [mk, ExceptT.mk]
  split
  · exact ⟨[], by simp, rfl, fun h hh => by cases hh⟩
  · exact ⟨[], by simp, rfl, fun h hh => by cases hh; exact noLim_mRead S⟩

theorem lsat_connect (up : Upstream) :
    LSat ((mops S).connect up) (fun r L => L = [] ∧ ∀ l, r = .ok l → LinkOk l) := by
  intro w
  show ∃ L, (mConnect up w).2.lio = w.lio ++ L ∧ L = [] ∧ ∀ l, (mConnect up w).1 = .ok l → LinkOk l
  unfold mConnect
  simp only [mk, ExceptT.mk]
  split
  · exact ⟨[], by simp [World.emit], rfl, fun l hl => by cases hl; exact linkOk_mLink _ _ _⟩
  · exact ⟨[], by simp [World.emit], rfl, fun l hl => by cases hl⟩

/-- Frame steps: bind, pure, throw, `tryCatch`, `if`/`match`, the effects and the link
operations, and the lemmas proved before (by `assumption` or `apply`). -/
macro "nolim" : tactic => `(tactic| repeat' (first
  | exact NoLim.pure _
  | exact NoLim.throw _
  | assumption
  | exact noLim_monoMs _
  | exact noLim_nowSecs _
  | exact noLim_dateCache _
  | exact noLim_setDateCache _ _
  | exact noLim_stat _ _
  | exact noLim_listDir _ _
  | exact noLim_readWhole _ _ _ _
  | exact noLim_gzipFile _ _ _ _ _
  | exact noLim_logLine _ _
  | exact noLim_warn _ _
  | exact noLim_boundarySeq _
  | exact noLim_setBoundarySeq _ _
  | (apply LinkOk.recv; assumption)
  | (apply LinkOk.send; assumption)
  | (apply LinkOk.close; assumption)
  | (apply LinkOk.limit; assumption)
  | (apply noLim_sendB; assumption)
  | (apply noLim_closeConn; assumption)
  | (apply noLim_sendFileRange; assumption)
  | (apply noLim_sendErrorPage; assumption)
  | (apply noLim_sendSimple; assumption)
  | exact noLim_baseHeadersNow _
  | exact noLim_baseHeadersAt _ _
  | apply NoLim.tryCatch
  | apply NoLim.bind
  | (intro _)
  | (dsimp only)
  | split))

section
variable {S}

theorem noLim_sendB (c : Link M) (hc : LinkOk c) (b : Bytes) : NoLim (sendB c b) := hc.send _

theorem noLim_closeConn (c : Link M) (hc : LinkOk c) : NoLim (closeConn c) := by
  unfold closeConn; exact NoLim.tryCatch hc.close (fun _ => NoLim.pure _)

theorem noLim_dateFor (now : Int) : NoLim (dateFor (mops S) now) := by
  unfold dateFor
  refine NoLim.bind (noLim_dateCache S) (fun p => ?_)
  split
  · exact NoLim.pure _
  · exact NoLim.bind (noLim_setDateCache S _) (fun _ => NoLim.pure _)

theorem noLim_baseHeadersAt (cx : Shell.Ctx) (now : Int) : NoLim (baseHeadersAt (mops S) cx now) := by
  unfold baseHeadersAt
  exact NoLim.bind (noLim_dateFor now) (fun _ => NoLim.pure _)

theorem noLim_baseHeadersNow (cx : Shell.Ctx) : NoLim (baseHeadersNow (mops S) cx) := by
  unfold baseHeadersNow
  exact NoLim.bind (noLim_nowSecs S) (fun now => noLim_baseHeadersAt cx now)

theorem noLim_sendSimple (cx : Shell.Ctx) (c : Link M) (hc : LinkOk c) (head keep : Bool) (code : Nat)
    (ct b : Bytes) (ex : List (Bytes × Bytes)) : NoLim (sendSimple (mops S) cx c head keep code ct b ex) := by
  unfold sendSimple
  exact NoLim.bind (noLim_baseHeadersNow cx)
    (fun _ => NoLim.bind (noLim_sendB c hc _) (fun _ => NoLim.pure _))

theorem noLim_sendErrorPage (cx : Shell.Ctx) (c : Link M) (hc : LinkOk c) (head : Bool) (code : Nat) :
    NoLim (sendErrorPage (mops S) cx c head code) := by
  unfold sendErrorPage; exact noLim_sendSimple cx c hc _ _ _ _ _ _

theorem noLim_skipFile (h : FileH M) (hr : ∀ n, NoLim (h.read n)) :
    ∀ fuel left, NoLim (skipFile h fuel left) := by
  intro fuel
  induction fuel with
  | zero => intro left; unfold skipFile; exact NoLim.pure _
  | succ n ih =>
    intro left; unfold skipFile
    split
    · exact NoLim.pure _
    · exact NoLim.bind (hr _) (fun ch => by split <;> first | exact NoLim.pure _ | exact ih _)

theorem noLim_sendPieces (c : Link M) (hc : LinkOk c) (h : FileH M) (hr : ∀ n, NoLim (h.read n)) :
    ∀ fuel left, NoLim (sendPieces c h fuel left) := by
  intro fuel
  induction fuel with
  | zero => intro left; unfold sendPieces; exact NoLim.pure _
  | succ n ih =>
    intro left; unfold sendPieces
    split
    · exact NoLim.pure _
    · refine NoLim.bind (hr _) (fun ch => ?_)
      split
      · exact NoLim.pure _
      · exact NoLim.bind (hc.send _) (fun _ => ih _)

theorem noLim_readPieces (h : FileH M) (hr : ∀ n, NoLim (h.read n)) :
    ∀ fuel left acc, NoLim (readPieces h fuel left acc) := by
  intro fuel
  induction fuel with
  | zero => intro left acc; unfold readPieces; exact NoLim.pure _
  | succ n ih =>
    intro left acc; unfold readPieces
    split
    · exact NoLim.pure _
    · refine NoLim.bind (hr _) (fun ch => ?_)
      split
      · exact NoLim.pure _
      · exact ih _ _

theorem noLim_sendFileRange (c : Link M) (hc : LinkOk c) (path : String) (off len : Nat) :
    NoLim (sendFileRange (mops S) c path off len) := by
  unfold sendFileRange
  refine NoLim.bindR (lsat_openFile S path) (fun h hr => ?_)
  exact NoLim.bind (noLim_skipFile h hr _ _)
    (fun _ => NoLim.bind (noLim_sendPieces c hc h hr _ _) (fun _ => NoLim.pure _))

theorem noLim_readFileRange (path : String) (off len : Nat) :
    NoLim (readFileRange (mops S) path off len) := by
  unfold readFileRange
  refine NoLim.bindR (lsat_openFile S path) (fun h hr => ?_)
  exact NoLim.bind (noLim_skipFile h hr _ _) (fun _ => noLim_readPieces h hr _ _ _)

theorem noLim_readParts (path : String) : ∀ ps, NoLim (readParts (mops S) path ps) := by
  intro ps
  induction ps with
  | nil => unfold readParts; exact NoLim.pure _
  | cons p ps ih =>
    unfold readParts
    exact NoLim.bind (noLim_readFileRange path _ _) (fun _ => NoLim.bind ih (fun _ => NoLim.pure _))

theorem noLim_sendMultipart (cx : Shell.Ctx) (c : Link M) (hc : LinkOk c) (req : Request)
    (pathS : String) (base : List (Bytes × Bytes)) (mime : Bytes) (fsize : Nat)
    (hs : List (Bytes × Bytes)) (ps : List (Nat × Nat)) (sendBody : Bool) (whole : M Out)
    (hw : NoLim whole) :
    NoLim (sendMultipart (mops S) cx c req pathS base mime fsize hs ps sendBody whole) := by
  unfold sendMultipart
  refine NoLim.bind (noLim_readParts pathS ps) (fun _ => NoLim.bind (noLim_boundarySeq S) (fun _ => ?_))
  split
  · exact NoLim.bind (noLim_setBoundarySeq S _)
      (fun _ => NoLim.bind (noLim_sendB c hc _) (fun _ => NoLim.pure _))
  · exact hw

theorem noLim_ranged (c : Link M) (hc : LinkOk c) (hdr : Bytes) (pathS : String) (off len : Nat)
    (k : Nat → Out) :
    NoLim (sendB c hdr >>= fun _ => sendFileRange (mops S) c pathS off len >>= fun n => Pure.pure (k n)) :=
  NoLim.bind (noLim_sendB c hc _) (fun _ =>
    NoLim.bind (noLim_sendFileRange c hc _ _ _) (fun _ => NoLim.pure _))

theorem noLim_sendFileAs (cx : Shell.Ctx) (c : Link M) (hc : LinkOk c) (req preq : Request) (path : Bytes)
    (size : Nat) (mtime : Int) (eff : Settings) (err : Option (Nat × List (Bytes × Bytes))) (whole : M Out)
    (hw : NoLim whole) :
    NoLim (sendFileAs (mops S) cx c req preq path size mtime eff err whole) := by
  unfold sendFileAs
  split
  · exact noLim_sendErrorPage cx c hc _ _
  · refine NoLim.bind (noLim_nowSecs S) (fun now => NoLim.bind (noLim_baseHeadersAt cx now) (fun base => ?_))
    split
    · refine NoLim.bind (noLim_gzipFile S _ _ _ _) (fun z => ?_)
      refine NoLim.bind (noLim_sendB c hc _) (fun _ => ?_)
      try dsimp only
      nolim
    · exact noLim_sendSimple cx c hc _ _ _ _ _ _
    · exact noLim_sendMultipart cx c hc _ _ _ _ _ _ _ _ _ hw
    · split
      · exact NoLim.bind (noLim_sendB c hc _) (fun _ => NoLim.pure _)
      · try dsimp only
        split
        · refine NoLim.bind (noLim_readWhole S _ _ _) (fun data => ?_)
          split
          · exact NoLim.bind (hc.send _) (fun _ => NoLim.pure _)
          · exact noLim_ranged c hc _ _ _ _ _
        · exact noLim_ranged c hc _ _ _ _ _

theorem noLim_sendFile (cx : Shell.Ctx) (c : Link M) (hc : LinkOk c) (req : Request) (path : Bytes)
    (size : Nat) (mtime : Int) (eff : Settings) (err : Option (Nat × List (Bytes × Bytes))) :
    NoLim (sendFile (mops S) cx c req path size mtime eff err) := by
  unfold sendFile
  exact noLim_sendFileAs cx c hc _ _ _ _ _ _ _ _
    (noLim_sendFileAs cx c hc _ _ _ _ _ _ _ _ (noLim_sendErrorPage cx c hc _ _))

/-! ### The proxy -/

theorem noLim_readUpHead (c : Link M) (hc : LinkOk c) (dl : Nat) :
    ∀ fuel buf scan, NoLim (readUpHead (mops S) c dl fuel buf scan) := by
  intro fuel
  induction fuel with
  | zero => intro buf scan; unfold readUpHead; nolim
  | succ n ih =>
    intro buf scan; unfold readUpHead; nolim
    all_goals exact ih _ _

theorem noLim_readFinal (cx : Shell.Ctx) (c us : Link M) (hc : LinkOk c) (hu : LinkOk us)
    (minor dl : Nat) : ∀ n buf, NoLim (readFinal (mops S) cx c us minor dl n buf) := by
  intro n
  induction n with
  | zero => intro buf; unfold readFinal; exact NoLim.pure _
  | succ n ih =>
    intro buf; unfold readFinal
    refine NoLim.bind (noLim_readUpHead us hu dl _ _ _) (fun h => ?_)
    nolim
    all_goals exact ih _

theorem noLim_askUpstream (cx : Shell.Ctx) (c us : Link M) (hc : LinkOk c) (hu : LinkOk us)
    (req : Request) (body : ByteArray) (up : Upstream) (target method : Bytes)
    (fields : List (Bytes × Bytes)) :
    NoLim (askUpstream (mops S) cx c us req body up target method fields) := by
  unfold askUpstream
  refine NoLim.tryCatch ?_ (fun _ => by nolim)
  refine NoLim.bind (hu.send _) (fun _ => NoLim.bind (noLim_monoMs S) (fun _ => ?_))
  exact noLim_readFinal cx c us hc hu _ _ _ _

theorem noLim_sendRelayOut (c : Link M) (hc : LinkOk c) (d : ByteArray) (o : RelayOut) :
    NoLim (sendRelayOut c d o) := by
  unfold sendRelayOut; nolim

theorem noLim_sendRelayChunk (c : Link M) (hc : LinkOk c) (d : ByteArray) (o : RelayOut) (fin : Bool) :
    NoLim (sendRelayChunk c d o fin) := by
  unfold sendRelayChunk; nolim

theorem noLim_sendPiece (c : Link M) (hc : LinkOk c) (chunked : Bool) (st : RelaySt) (d : ByteArray) :
    NoLim (sendPiece c chunked st d) := by
  unfold sendPiece
  split
  · exact noLim_sendRelayChunk c hc _ _ _
  · exact noLim_sendRelayOut c hc _ _

theorem noLim_relayEof (c : Link M) (hc : LinkOk c) (chunked : Bool) (st : RelaySt) (acc : Nat) :
    NoLim (relayEof c chunked st acc) := by
  unfold relayEof; nolim

theorem noLim_relayLoop (up c : Link M) (hu : LinkOk up) (hc : LinkOk c) (chunked : Bool) :
    ∀ fuel st piece acc, NoLim (relayLoop up c chunked fuel st piece acc) := by
  intro fuel
  induction fuel with
  | zero =>
    intro st piece acc; unfold relayLoop
    split
    · exact NoLim.pure _
    · refine NoLim.bind (noLim_sendPiece c hc _ _ _) (fun _ => ?_)
      nolim
  | succ n ih =>
    intro st piece acc; unfold relayLoop
    split
    · exact NoLim.pure _
    · refine NoLim.bind (noLim_sendPiece c hc _ _ _) (fun _ => ?_)
      split
      · exact NoLim.pure _
      · refine NoLim.bind (hu.recv _) (fun r => ?_)
        split
        · exact ih _ _ _
        · exact noLim_relayEof c hc _ _ _
        · exact NoLim.pure _

theorem noLim_relayBody (cx : Shell.Ctx) (up c : Link M) (hu : LinkOk up) (hc : LinkOk c)
    (mode : RelayMode) (rest : ByteArray) (chunked : Bool) :
    NoLim (relayBody cx up c mode rest chunked) := by
  unfold relayBody
  exact NoLim.tryCatch (noLim_relayLoop up c hu hc _ _ _ _ _) (fun _ => NoLim.pure _)

theorem noLim_proxyOn (cx : Shell.Ctx) (c us : Link M) (hc : LinkOk c) (hu : LinkOk us)
    (req : Request) (body : ByteArray) (up : Upstream) (target method : Bytes)
    (fields adds : List (Bytes × Bytes)) :
    NoLim (proxyOn (mops S) cx c us req body up target method fields adds) := by
  unfold proxyOn
  refine NoLim.bind (noLim_askUpstream cx c us hc hu _ _ _ _ _ _) (fun r => ?_)
  split
  · exact NoLim.bind (noLim_closeConn us hu) (fun _ => noLim_sendErrorPage cx c hc _ _)
  · refine NoLim.bind (NoLim.tryCatch (noLim_baseHeadersNow cx)
      (fun _ => NoLim.bind (noLim_closeConn us hu) (fun _ => NoLim.throw _))) (fun _ => ?_)
    refine NoLim.bind (NoLim.tryCatch (noLim_sendB c hc _)
      (fun _ => NoLim.bind (noLim_closeConn us hu) (fun _ => NoLim.throw _))) (fun _ => ?_)
    exact NoLim.bind (noLim_relayBody cx us c hu hc _ _ _)
      (fun _ => NoLim.bind (noLim_closeConn us hu) (fun _ => NoLim.pure _))

theorem noLim_proxyRequest (cx : Shell.Ctx) (c : Link M) (hc : LinkOk c) (req : Request)
    (body : ByteArray) (up : Upstream) (target method : Bytes) (adds sets : List (Bytes × Bytes))
    (vars : Vars) : NoLim (proxyRequest (mops S) cx c req body up target method adds sets vars) := by
  unfold proxyRequest
  split
  · exact NoLim.bind (noLim_warn S _) (fun _ => noLim_sendErrorPage cx c hc _ _)
  · exact noLim_sendErrorPage cx c hc _ _
  · exact noLim_sendSimple cx c hc _ _ _ _ _ _
  · refine NoLim.bindR (R := fun r => ∀ l, r = some l → LinkOk l) ?_ (fun r hr => ?_)
    · refine LSat.tryCatch (Q1 := fun r L => L = [] ∧ ∀ a, r = .ok a → ∀ l, a = some l → LinkOk l)
        (LSat.bind (lsat_connect S up) (fun l L1 h1 => LSat.pure ⟨by simpa using h1.1,
          fun a ha l' hl' => by cases ha; cases hl'; exact h1.2 l rfl⟩) (fun e L1 h1 => ⟨h1.1, fun a ha => by cases ha⟩))
        (fun a L1 h1 => h1) (fun e L1 h1 => ?_)
      refine LSat.bind (noLim_warn S _).lsat (fun _ L2 h2 => LSat.pure ⟨by simp [h1.1, h2], fun a ha l hl => ?_⟩)
        (fun e' L2 h2 => ⟨by simp [h1.1, h2], fun a ha => by cases ha⟩)
      cases ha; cases hl
    · split
      · exact noLim_sendErrorPage cx c hc _ _
      · rename_i us
        exact noLim_proxyOn cx c us hc (hr us rfl) _ _ _ _ _ _ _

/-! ### The answer -/

theorem noLim_sendAnswer (cx : Shell.Ctx) (c : Link M) (hc : LinkOk c) (req : Request)
    (body : ByteArray) (f : Final) : NoLim (sendAnswer (mops S) cx c req body f) := by
  cases f with
  | simple code ct b ex => unfold sendAnswer; exact noLim_sendSimple cx c hc _ _ _ _ _ _
  | listing dir uri code ex =>
    unfold sendAnswer
    exact NoLim.bind (noLim_listDir S _) (fun _ => noLim_sendSimple cx c hc _ _ _ _ _ _)
  | file p size mtime eff err => unfold sendAnswer; exact noLim_sendFile cx c hc _ _ _ _ _ _
  | proxy up target method fwd adds sets pv =>
    unfold sendAnswer; exact noLim_proxyRequest cx c hc _ _ _ _ _ _ _ _
  | close => unfold sendAnswer; exact NoLim.pure _
  | cycle uri => unfold sendAnswer; exact NoLim.pure _
  | limit a hop => unfold sendAnswer; exact NoLim.pure _

/-- **The answer does not touch the limiter**: whatever `answerRequest` decided (an in-memory
answer, a file, a listing, the proxy and its relay), sending it neither calls the limiter nor
waits, in every world. -/
theorem answerFinal_noLim (cx : Shell.Ctx) (c : Link M) (hc : LinkOk c) (req : Request)
    (body : ByteArray) (f : Final) : NoLim (answerFinal (mops S) cx c req body f) := by
  cases f with
  | cycle uri =>
    unfold answerFinal
    exact NoLim.bind (noLim_warn S _) (fun _ => noLim_sendAnswer cx c hc req body _)
  | limit a hop => unfold answerFinal; exact noLim_sendAnswer (S := S) cx c hc req body _
  | simple code ct b ex => unfold answerFinal; exact noLim_sendAnswer (S := S) cx c hc req body _
  | file p size mtime eff err => unfold answerFinal; exact noLim_sendAnswer (S := S) cx c hc req body _
  | listing dir uri code ex => unfold answerFinal; exact noLim_sendAnswer (S := S) cx c hc req body _
  | close => unfold answerFinal; exact noLim_sendAnswer (S := S) cx c hc req body _
  | proxy up target method fwd adds sets pv => unfold answerFinal; exact noLim_sendAnswer (S := S) cx c hc req body _

theorem noLim_runServe : ∀ p : SStep, NoLim (runServe (mops S) p) := by
  intro p
  induction p with
  | done f => unfold runServe; exact NoLim.pure _
  | stat q k ih => unfold runServe; exact NoLim.bind (noLim_stat S q) (fun a => ih a)

end

/-! ## The limiter's records of one request -/

/-- The wait for a delay of `d` ms: one `sleep d`, none when `d` is 0. -/
def pauseLog (d : Nat) : List LimIO := if d > 0 then [.sleep d] else []

/-- Giving back the places `held` of client `k`: nothing when there are none, else exactly one
`free` of exactly those places. -/
def FreeLog (k : ClientAddr) (held : List LimitConn) (F : List LimIO) : Prop :=
  (held.isEmpty = true ∧ F = []) ∨ (held.isEmpty = false ∧ ∃ r, F = [.call (.free k held) r])

/-- **The limiter calls and waits of one request of client `k`**: nothing; or a question (`ask`,
with a clock reading, the limits of the hop and the gates decided so far) with the reply `r` it
got, then a wait of exactly `r.delay` ms when that is not 0, then the records of the rest of the
request (again of this form), then — when the reply took `limit_conn` places — exactly one `free`
of exactly those places for the same client. -/
inductive LimLog (k : ClientAddr) : List LimIO → Prop
  | none : LimLog k []
  | ask (now : Nat) (a : LimitAsk) (rg cg : Gate) (r : LimReply) (rest F : List LimIO) :
      LimLog k rest → FreeLog k r.took F →
      LimLog k (.call (.ask k now a rg cg) r :: (pauseLog r.delay ++ rest ++ F))

theorem lsat_limitCall (c : LimCall) :
    LSat ((mops S).limit c) (fun res L => ∃ r, res = .ok r ∧ L = [.call c r]) :=
  fun w => ⟨_, rfl, _, rfl, rfl⟩

theorem lsat_pause (d : Nat) :
    LSat (pause (mops S) d) (fun res L => res = .ok () ∧ L = pauseLog d) := by
  unfold pause
  split
  · rename_i hd
    exact fun w => ⟨_, rfl, rfl, by simp [pauseLog, hd]⟩
  · rename_i hd
    exact LSat.pure ⟨rfl, by simp [pauseLog, hd]⟩

theorem lsat_release (cx : Shell.Ctx) (held : List LimitConn) :
    LSat (release (mops S) cx held) (fun res L => res = .ok () ∧ FreeLog cx.client held L) := by
  unfold release
  split
  · rename_i h
    exact LSat.pure ⟨rfl, .inl ⟨h, rfl⟩⟩
  · rename_i h
    refine LSat.bind (lsat_limitCall S _) (fun r L1 h1 => ?_) (fun e L1 h1 => by
      obtain ⟨r, hr, -⟩ := h1; cases hr)
    obtain ⟨r', hr, rfl⟩ := h1
    cases hr
    exact LSat.pure ⟨rfl, .inr ⟨by simpa using h, r, by simp⟩⟩

/-- `withRelease held x`: what `x` records, then the `free` of `held` (when not empty), whether
`x` returned or threw. -/
theorem lsat_withRelease (cx : Shell.Ctx) (held : List LimitConn) (x : M Out)
    {P : List LimIO → Prop} (hx : LSat x (fun _ L => P L)) :
    LSat (withRelease (mops S) cx held x) (fun _ L => ∃ L0 F, P L0 ∧ FreeLog cx.client held F ∧
      L = L0 ++ F) := by
  unfold withRelease
  refine LSat.bind (Q1 := fun r L => (∃ e L0 F, r = .error e ∧ P L0 ∧ FreeLog cx.client held F ∧
      L = L0 ++ F) ∨ (∃ o, r = .ok o ∧ P L))
    (LSat.tryCatch hx (fun a L1 h1 => .inr ⟨a, rfl, h1⟩) (fun e L1 h1 => ?_)) (fun out L1 h1 => ?_)
    (fun e L1 h1 => ?_)
  · exact LSat.bind (lsat_release S cx held)
      (fun _ L2 h2 => LSat.throw (.inl ⟨e, L1, L2, rfl, h1, h2.2, by simp⟩))
      (fun e' L2 h2 => by cases h2.1)
  · refine LSat.bind (lsat_release S cx held) (fun _ L2 h2 => LSat.pure ?_) (fun e' L2 h2 => by cases h2.1)
    rcases h1 with ⟨e, L0, F, he, -⟩ | ⟨o, ho, hp⟩
    · cases he
    · exact ⟨L1, L2, hp, h2.2, by simp⟩
  · rcases h1 with ⟨e', L0, F, he, h0, hf, hl⟩ | ⟨o, ho, _⟩
    · exact ⟨L0, F, h0, hf, hl⟩
    · cases ho

/-- **The limiter's records of a request (`gated`)**: in every world (any limiter state, any
clock, any file system, any network, failed writes and exceptions included), every run of
`gated` appends a `LimLog` of the request's client: each wait right after the question that
decided it, of exactly its delay; each question that took places matched by exactly one `free`
of those places, after everything the request did after the question. -/
theorem gated_limLog (cx : Shell.Ctx) (c : Link M) (hc : LinkOk c) (req : Request) (body : ByteArray) :
    ∀ n g, LSat (gated (mops S) cx c req body n g) (fun _ L => LimLog cx.client L) := by
  intro n
  induction n with
  | zero =>
    intro g
    unfold gated
    refine LSat.bind (noLim_runServe _).lsat (fun f L1 h1 => ?_) (fun e L1 h1 => ?_)
    · obtain rfl : L1 = [] := h1
      exact LSat.mono (answerFinal_noLim cx c hc req body f).lsat (fun r L2 h2 => by
        obtain rfl : L2 = [] := h2; exact .none)
    · obtain rfl : L1 = [] := h1; exact .none
  | succ n ih =>
    intro g
    unfold gated
    refine LSat.bind (noLim_runServe _).lsat (fun f L1 h1 => ?_) (fun e L1 h1 => ?_)
    rotate_left
    · obtain rfl : L1 = [] := h1; exact .none
    obtain rfl : L1 = [] := h1
    have hother : ∀ f', LSat (answerFinal (mops S) cx c req body f') (fun _ L => LimLog cx.client ([] ++ L)) :=
      fun f' => LSat.mono (answerFinal_noLim cx c hc req body f').lsat (fun r L h => by
        obtain rfl : L = [] := h; exact .none)
    cases f with
    | limit a hop =>
      refine LSat.bind (noLim_monoMs S).lsat (fun now L2 h2 => ?_) (fun e L2 h2 => by
        obtain rfl : L2 = [] := h2; exact .none)
      obtain rfl : L2 = [] := h2
      refine LSat.bind (lsat_limitCall S _) (fun r L3 h3 => ?_) (fun e L3 h3 => by
        obtain ⟨r, hr, -⟩ := h3; cases hr)
      obtain ⟨r', hr, rfl⟩ := h3
      cases hr
      refine LSat.mono (lsat_withRelease S cx _ _ (P := fun L => ∃ rest, LimLog cx.client rest ∧
          L = pauseLog r.delay ++ rest) ?_) (fun res L h => ?_)
      · refine LSat.bind (lsat_pause S _) (fun _ L4 h4 => LSat.mono (ih _) (fun res L5 h5 =>
          ⟨L5, h5, by rw [h4.2]⟩)) (fun e L4 h4 => by cases h4.1)
      · obtain ⟨L0, F, ⟨rest, hrest, rfl⟩, hF, rfl⟩ := h
        have := LimLog.ask now a g.req g.conn r rest F hrest hF
        simpa [List.append_assoc] using this
    | cycle uri => exact hother _
    | simple code ct b ex => exact hother _
    | file p size mtime eff err => exact hother _
    | listing dir uri code ex => exact hother _
    | close => exact hother _
    | proxy up target method fwd adds sets pv => exact hother _

/-- `handle` is `gated` with the shell's budget of three questions, from undecided gates. -/
theorem handle_limLog (cx : Shell.Ctx) (ch : Chan) (sc : Bytes) (sni : Option Bytes) (req : Request)
    (body : ByteArray) :
    LSat (handle (mops S) cx (mLink ch sc sni) req body) (fun _ L => LimLog cx.client L) :=
  gated_limLog S cx _ (linkOk_mLink ch sc sni) req body 3 {}

/-! ## The limiter's clock and the bounds of R55/R56 -/

/-- The limiter's time after a call is never earlier than before it, and an `ask` uses the time
it keeps (`max now last`). -/
theorem limTrans_times (rz : List ReqZone) (cz : List ConnZone) (c : LimCall) (s : LimState) :
    s.2 ≤ (limTrans rz cz c s).2.2 ∧
    ∀ k now a rg cg, c = .ask k now a rg cg → (limTrans rz cz c s).2.2 = max now s.2 := by
  obtain ⟨lim, last⟩ := s
  cases c with
  | ask k now a rg cg => exact ⟨Nat.le_max_right _ _, fun _ _ _ _ _ h => by cases h; rfl⟩
  | free k held => exact ⟨Nat.le_refl _, fun _ _ _ _ _ h => by cases h⟩

/-- The `LimEvent` a call is, at the limiter's time (`max now last` for an `ask`, `last` for a
`free`). -/
def limEventOf (c : LimCall) (last : Nat) : LimEvent :=
  match c with
  | .ask k now a rg cg => .ask k (max now last) a rg cg
  | .free k held => .free k last held

/-- Apply a sequence of calls from a state: the final state and the events, in order. -/
def limTransRun (rz : List ReqZone) (cz : List ConnZone) : LimState → List LimCall → LimState × List LimEvent
  | s, [] => (s, [])
  | s, c :: cs =>
    let r := limTransRun rz cz (limTrans rz cz c s).2 cs
    (r.1, limEventOf c s.2 :: r.2)

theorem limTransRun_time_ge (rz : List ReqZone) (cz : List ConnZone) :
    ∀ (cs : List LimCall) (s : LimState), ∀ e ∈ (limTransRun rz cz s cs).2, s.2 ≤ e.time := by
  intro cs
  induction cs with
  | nil => intro s e he; simp [limTransRun] at he
  | cons c cs ih =>
    intro s e he
    simp only [limTransRun, List.mem_cons] at he
    rcases he with rfl | he
    · cases c with
      | ask k now a rg cg => exact Nat.le_max_right _ _
      | free k held => exact Nat.le_refl _
    · exact Nat.le_trans (limTrans_times rz cz c s).1 (ih _ e he)

/-- **The calls of every connection, in the order the mutex took them, are `LimEvent`s in time
order, and the limiter after them is `limAfter` of those events** (`limTrans` is `limStep` at the
limiter's time). So the window bound of R55 and the count of R56 apply to whatever the shell does,
however the connections interleave and whatever their clocks read. -/
theorem limTransRun_events (rz : List ReqZone) (cz : List ConnZone) :
    ∀ (cs : List LimCall) (s : LimState),
      List.Pairwise (fun a b => a.time ≤ b.time) (limTransRun rz cz s cs).2 ∧
      (limTransRun rz cz s cs).1.1 = limAfter rz cz s.1 (limTransRun rz cz s cs).2 := by
  intro cs
  induction cs with
  | nil => intro s; exact ⟨.nil, rfl⟩
  | cons c cs ih =>
    intro s
    obtain ⟨hp, ha⟩ := ih (limTrans rz cz c s).2
    refine ⟨List.Pairwise.cons ?_ hp, ?_⟩
    · intro e he
      have h1 := limTransRun_time_ge rz cz cs (limTrans rz cz c s).2 e he
      obtain ⟨lim, last⟩ := s
      cases c with
      | ask k now a rg cg => simpa [limEventOf, LimEvent.time, limTrans] using h1
      | free k held => simpa [limEventOf, LimEvent.time, limTrans] using h1
    · show (limTransRun rz cz (limTrans rz cz c s).2 cs).1.1 =
        limAfter rz cz (limStep rz cz s.1 (limEventOf c s.2)).1 (limTransRun rz cz (limTrans rz cz c s).2 cs).2
      rw [ha]
      obtain ⟨lim, last⟩ := s
      cases c <;> rfl

/-- **R55's window bound for the shell's calls, with no assumption on their order**: from a fresh
limiter, whatever calls the connections make (in the order the mutex takes them) and whatever their
clocks read, a client's requests let through by a `limit_req` zone in any window of the limiter's
time obey the leaky-bucket bound. -/
theorem limTrans_window (seed : Nat) (rz : List ReqZone) (cz : List ConnZone) (j : Nat) (z : ReqZone)
    (hz : rz[j]? = some z) (cs : List LimCall) (k : ClientAddr) (t0 t1 B : Nat)
    (hB : ∀ now a rg cg r, LimEvent.ask k now a rg cg ∈ (limTransRun rz cz (Limiter.init seed rz cz, 0) cs).2 →
      reqAskOf a.reqs z = some r → r.burst ≤ B) :
    1000000 * reqPassed rz cz z k t0 t1 (Limiter.init seed rz cz) (limTransRun rz cz (Limiter.init seed rz cz, 0) cs).2 ≤
      z.rate * (t1 - t0) + 1000000 * (B + 1) :=
  limit_req_window seed rz cz j z hz _ k t0 t1 B (limTransRun_events rz cz cs _).1 hB

end LeanNginx.Spec
