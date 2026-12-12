import LeanNginx.Shell
/-!
# A pure model of the shell's effects

`LeanNginx/Shell.lean` is generic over its effects; `lnginx` runs it with the real ones
(`Main.ioOps`). Here the same functions run over a pure model, `M = ExceptT IO.Error (StateM
World)`: a `World` holds everything the outside can do, as data, and the *trace* of what the
server did on the network.

* **Input streams.** `crx`: what each read on the client connection returns, in order (data, the
  peer closed, a timeout, an error); `urx` the same for the upstream connections; `conn`: whether
  each upstream connection attempt succeeds; `wfail`: whether each write fails; `hs`: how the TLS
  handshake ends. When a list runs out, reads see the peer close, connections fail and writes
  succeed.
* **The file system.** Each `stat` gets the next answer of a stream `sts`, whatever the path (so
  a path asked twice may get two answers, as on a disk that changes); a file's bytes and a
  directory's entries come from a snapshot `S : Snap` that need not agree with those answers (a
  file may change between its `stat` and its read). The gzip encoding of a file is an arbitrary
  function `S.gzip` of its bytes and the level (the server computes it with lean-zip, whose
  round trip is `gzip_roundtrip`; the model does not depend on it).
* **The clocks** are arbitrary readings (`ms`, `secs`).
* **The limiter** `lim` is any state (other connections share it); each call applies `limTrans`
  and is recorded in `lio` with its reply, as are the waits.
* **The trace** `tr` records every network event, in order: reads with their results, writes with
  their bytes, closes, upstream connections. Logging, `stat` and file reads leave no event.

Every theorem of `SpecShell.lean` holds for *every* world: every input stream, every file system,
every clock. What the model does not decide is what the real effects are: that a read returns the
bytes the peer sent, that a write sends its bytes, that a file read returns the file's bytes.
Those are the trusted primitives listed in `Requirements.lean` ("Outside this contract").

`Sat x Q`: run in any world (keeping `Inv`, the `Date` cache holding the `httpDate` of its
second), `x` appends events `es` to the trace and `Q r es` holds of its result `r`. The lemmas
below compose it over `bind`, `tryCatch`, `pure`, `throw`.
-/

namespace LeanNginx.Model
open LeanNginx LeanNginx.Shell

/-- What one read returns. -/
inductive Rx where
  | data (d : ByteArray)
  | eof
  | timeout
  | err
  deriving Inhabited

/-- A connection: the client's plain TCP one, the client's TLS one (application data through
LeanTLS), or the `i`-th upstream connection. -/
inductive Chan where
  | client
  | tls
  | up (i : Nat)
  deriving DecidableEq

/-- A network event. -/
inductive Ev where
  | recv (ch : Chan) (r : Rx)
  | send (ch : Chan) (b : ByteArray)
  | close (ch : Chan)
  /-- A connection attempt to `up` that succeeded, as channel `.up i`. -/
  | connect (up : Upstream) (i : Nat)
  /-- A connection attempt to `up` that failed. -/
  | connectFail (up : Upstream)

/-- How the TLS handshake ends. -/
inductive Hs where
  | tls
  | plain
  | failed
  | err
  deriving DecidableEq

/-- What the shell did with the limiter: a call with the reply it got, or a wait. -/
inductive LimIO where
  | call (c : LimCall) (r : LimReply)
  | sleep (ms : Nat)

structure World where
  crx : List Rx := []
  urx : List Rx := []
  conn : List Bool := []
  wfail : List Bool := []
  hs : Hs := .tls
  sni : Option Bytes := none
  ms : List Nat := []
  secs : List Int := []
  dc : Int × Bytes := (0, httpDate 0)
  /-- What each `stat` returns, in order (exhausted: nothing there). The answers are a stream,
  not a function of the path: the disk may change between two questions, and the same path may
  get two different answers. -/
  sts : List (Option Kind) := []
  rfile : String := ""
  rpos : Nat := 0
  nup : Nat := 0
  /-- The multipart boundary counter (any number). -/
  bseq : Nat := 1
  /-- The `limit_req_zone`s and `limit_conn_zone`s the limiter was made for. -/
  rz : List ReqZone := []
  cz : List ConnZone := []
  /-- The limiter's state (any state: other connections of the worker share it). -/
  lim : LimState := (default, 0)
  /-- The limiter calls (with their replies) and the waits, in order. -/
  lio : List LimIO := []
  tr : List Ev := []

/-- The bytes of each file and the entries of each directory. -/
structure Snap where
  files : String → Option ByteArray := fun _ => none
  dirs : Bytes → Option (List Entry) := fun _ => none
  /-- The gzip encoding of a file's bytes at a level (any function). -/
  gzip : ByteArray → Nat → ByteArray := fun d _ => d

abbrev M := ExceptT IO.Error (StateM World)

/-- Run `x` in world `w`: its result and the world after. -/
def run {α : Type} (x : M α) (w : World) : Except IO.Error α × World := (x.run).run w

/-- An effect given by what it does to the world. -/
def mk {α : Type} (f : World → Except IO.Error α × World) : M α := ExceptT.mk f

theorem run_mk {α : Type} (f : World → Except IO.Error α × World) (w : World) : run (mk f) w = f w := rfl

theorem run_pure {α : Type} (a : α) (w : World) : run (pure a : M α) w = (.ok a, w) := rfl

theorem run_throw {α : Type} (e : IO.Error) (w : World) : run (throw e : M α) w = (.error e, w) := rfl

theorem run_bind {α β : Type} (x : M α) (f : α → M β) (w : World) :
    run (x >>= f) w = match run x w with
      | (.ok a, w') => run (f a) w'
      | (.error e, w') => (.error e, w') := by
  simp only [run, bind, ExceptT.bind, ExceptT.run, ExceptT.mk, ExceptT.bindCont, StateT.run,
    StateT.bind]
  rcases h : x w with ⟨r, w'⟩
  cases r <;> rfl

theorem run_tryCatch {α : Type} (x : M α) (h : IO.Error → M α) (w : World) :
    run (tryCatch x h) w = match run x w with
      | (.ok a, w') => (.ok a, w')
      | (.error e, w') => run (h e) w' := by
  simp only [run, tryCatch, MonadExcept.tryCatch, tryCatchThe, MonadExceptOf.tryCatch,
    ExceptT.tryCatch, ExceptT.run, ExceptT.mk, StateT.run, bind, StateT.bind]
  rcases hx : x w with ⟨r, w'⟩
  cases r <;> rfl

/-! ## The invariant and `Sat` -/

/-- The `Date` cache holds the `httpDate` of its second. -/
def Inv (w : World) : Prop := w.dc.2 = httpDate w.dc.1

/-- Run in any world that keeps `Inv`, `x` keeps it, appends events `es` to the trace, and its
result `r` satisfies `Q r es`. -/
def Sat {α : Type} (x : M α) (Q : Except IO.Error α → List Ev → Prop) : Prop :=
  ∀ w, Inv w → Inv (run x w).2 ∧ ∃ es, (run x w).2.tr = w.tr ++ es ∧ Q (run x w).1 es

theorem Sat.mono {α : Type} {x : M α} {Q Q' : Except IO.Error α → List Ev → Prop}
    (h : Sat x Q) (hq : ∀ r es, Q r es → Q' r es) : Sat x Q' := by
  intro w hw
  obtain ⟨hi, es, ht, hq'⟩ := h w hw
  exact ⟨hi, es, ht, hq _ _ hq'⟩

theorem Sat.pure {α : Type} {a : α} {Q : Except IO.Error α → List Ev → Prop} (h : Q (.ok a) []) :
    Sat (Pure.pure a : M α) Q := by
  intro w hw
  rw [run_pure]
  exact ⟨hw, [], by simp, h⟩

theorem Sat.throw {α : Type} {e : IO.Error} {Q : Except IO.Error α → List Ev → Prop}
    (h : Q (.error e) []) : Sat (MonadExcept.throw e : M α) Q := by
  intro w hw
  exact ⟨hw, [], by simp [run_throw], h⟩

theorem Sat.bind {α β : Type} {x : M α} {f : α → M β} {Q1 : Except IO.Error α → List Ev → Prop}
    {Q : Except IO.Error β → List Ev → Prop} (hx : Sat x Q1)
    (hok : ∀ a es1, Q1 (.ok a) es1 → Sat (f a) (fun r es2 => Q r (es1 ++ es2)))
    (herr : ∀ e es1, Q1 (.error e) es1 → Q (.error e) es1) : Sat (x >>= f) Q := by
  intro w hw
  obtain ⟨hi, es1, ht, hq⟩ := hx w hw
  rw [run_bind]
  rcases hr : run x w with ⟨r, w'⟩
  rw [hr] at hi ht hq
  cases r with
  | error e => exact ⟨hi, es1, ht, herr e es1 hq⟩
  | ok a =>
    obtain ⟨hi2, es2, ht2, hq2⟩ := hok a es1 hq w' hi
    exact ⟨hi2, es1 ++ es2, by rw [ht2, ht, List.append_assoc], hq2⟩

theorem Sat.tryCatch {α : Type} {x : M α} {h : IO.Error → M α}
    {Q1 Q : Except IO.Error α → List Ev → Prop} (hx : Sat x Q1)
    (hok : ∀ a es1, Q1 (.ok a) es1 → Q (.ok a) es1)
    (herr : ∀ e es1, Q1 (.error e) es1 → Sat (h e) (fun r es2 => Q r (es1 ++ es2))) :
    Sat (tryCatch x h) Q := by
  intro w hw
  obtain ⟨hi, es1, ht, hq⟩ := hx w hw
  rw [run_tryCatch]
  rcases hr : run x w with ⟨r, w'⟩
  rw [hr] at hi ht hq
  cases r with
  | ok a => exact ⟨hi, es1, ht, hok a es1 hq⟩
  | error e =>
    obtain ⟨hi2, es2, ht2, hq2⟩ := herr e es1 hq w' hi
    exact ⟨hi2, es1 ++ es2, by rw [ht2, ht, List.append_assoc], hq2⟩

/-- An effect that appends exactly `es` and keeps the date cache. -/
theorem Sat.mk {α : Type} {f : World → Except IO.Error α × World}
    {Q : Except IO.Error α → List Ev → Prop}
    (h : ∀ w, Inv w → Inv (f w).2 ∧ ∃ es, (f w).2.tr = w.tr ++ es ∧ Q (f w).1 es) :
    Sat (mk f) Q := by
  intro w hw
  rw [run_mk]
  exact h w hw

/-! ## The model's effects -/

/-- Append an event. -/
def World.emit (w : World) (e : Ev) : World := { w with tr := w.tr ++ [e] }

/-- The result of a read, as `Link.recv` gives it. -/
def Rx.result : Rx → Except IO.Error (Option (Option ByteArray))
  | .data d => .ok (some (some d))
  | .eof => .ok (some none)
  | .timeout => .ok none
  | .err => .error (IO.userError "read failed")

/-- A read on `ch`: the next result of the client's or the upstream's stream. -/
def mRecv (ch : Chan) (_ms : Nat) : M (Option (Option ByteArray)) := mk fun w =>
  match ch with
  | .up _ => ((w.urx.headD .eof).result, { w with urx := w.urx.tail }.emit (.recv ch (w.urx.headD .eof)))
  | _ => ((w.crx.headD .eof).result, { w with crx := w.crx.tail }.emit (.recv ch (w.crx.headD .eof)))

/-- A write on `ch`: recorded, then it fails if the next `wfail` says so. -/
def mSend (ch : Chan) (b : ByteArray) : M Unit := mk fun w =>
  (if w.wfail.headD false then .error (IO.userError "write failed") else .ok (),
    { w with wfail := w.wfail.tail }.emit (.send ch b))

/-- Close `ch`. -/
def mClose (ch : Chan) : M Unit := mk fun w => (.ok (), w.emit (.close ch))

/-- An effect that reads the world and changes nothing. -/
def mGet {α : Type} (f : World → α) : M α := mk fun w => (.ok (f w), w)

/-- A connection over channel `ch`. -/
def mLink (ch : Chan) (scheme : Bytes) (sni : Option Bytes) : Link M where
  recv := mRecv ch
  send := mSend ch
  close := mClose ch
  scheme := scheme
  sni := sni
  limit := fun _ => Pure.pure ()

/-- The client's plain connection. -/
def clientLink : Link M := mLink .client b!"http" none

/-- Connect to an upstream: the next `conn` result. -/
def mConnect (up : Upstream) : M (Link M) := mk fun w =>
  if w.conn.headD false then
    (.ok (mLink (.up w.nup) b!"http" none),
      { w with conn := w.conn.tail, nup := w.nup + 1 }.emit (.connect up w.nup))
  else (.error (IO.userError "connect failed"), { w with conn := w.conn.tail }.emit (.connectFail up))

/-- Read the open file. -/
def mRead (S : Snap) (n : Nat) : M ByteArray := mk fun w =>
  match S.files w.rfile with
  | none => (.error (IO.userError "read failed"), w)
  | some d =>
    let c := d.extract w.rpos (w.rpos + n)
    (.ok c, { w with rpos := w.rpos + c.size })

def mOpen (S : Snap) (p : String) : M (FileH M) := mk fun w =>
  match S.files p with
  | none => (.error (IO.userError "open failed"), w)
  | some _ => (.ok { read := mRead S }, { w with rfile := p, rpos := 0 })

/-- A whole file. -/
def mWhole (S : Snap) (p : String) : M ByteArray := mk fun w =>
  match S.files p with
  | none => (.error (IO.userError "open failed"), w)
  | some d => (.ok d, w)

/-- A directory's entries. -/
def mList (S : Snap) (p : Bytes) : M (List Entry) := mk fun w =>
  match S.dirs p with
  | none => (.error (IO.userError "opendir failed"), w)
  | some es => (.ok es, w)

/-- A limiter call: `limTrans` of the call on the world's limiter, recorded with its reply. -/
def mLimit (c : LimCall) : M LimReply := mk fun w =>
  (.ok (limTrans w.rz w.cz c w.lim).1,
    { w with lim := (limTrans w.rz w.cz c w.lim).2, lio := w.lio ++ [.call c (limTrans w.rz w.cz c w.lim).1] })

/-- The model's effects. -/
def mops (S : Snap) : Ops M where
  monoMs := mk fun w => (.ok (w.ms.headD 0), { w with ms := w.ms.tail })
  nowSecs := mk fun w => (.ok (w.secs.headD 0), { w with secs := w.secs.tail })
  dateCache := mGet (·.dc)
  setDateCache p := mk fun w => (.ok (), { w with dc := p })
  stat _ := mk fun w => (.ok (w.sts.headD none), { w with sts := w.sts.tail })
  listDir := mList S
  readWhole p _ _ := mWhole S p
  gzipFile p _ _ l := do
    let d ← mWhole S p
    Pure.pure (S.gzip d l)
  openFile := mOpen S
  logLine _ := Pure.pure ()
  warn _ := Pure.pure ()
  connect := mConnect
  boundarySeq := mGet (·.bseq)
  setBoundarySeq k := mk fun w => (.ok (), { w with bseq := k })
  limit c := mLimit c
  sleep ms := mk fun w => (.ok (), { w with lio := w.lio ++ [.sleep ms] })

/-- The TLS handshake: its outcome; a TLS connection is channel `.tls`. -/
def mAccept : M (Accepted M) := mk fun w =>
  match w.hs with
  | .tls => (.ok (.tls (mLink .tls b!"https" w.sni)), w)
  | .plain => (.ok .plain, w)
  | .failed => (.ok .failed, w)
  | .err => (.error (IO.userError "handshake failed"), w)

end LeanNginx.Model
