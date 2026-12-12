import LeanNginx.ShellModel
import LeanNginx.SpecConn
/-!
# What every connection does: the shell's loops, run over the model

`LeanNginx/Shell.lean` is the code `lnginx` runs for each connection (`Main.serveConn` calls
`Shell.serveConn` with the real effects). Here the same functions run over the pure model of
`ShellModel.lean`, and the theorems hold for every world: whatever the client and the upstream
send and when, whatever the file system holds, whatever the clocks say, whichever writes fail.

Part 1 states what each function appends to the trace (`Sat`); part 2 puts them together into
what a whole connection looks like on the wire (`ConnTrace`, R43–R46 in `Requirements.lean`).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace LeanNginx.Spec
open LeanNginx LeanNginx.Shell LeanNginx.Model LeanNginx.Proofs

variable (S : Snap)

/-! ## 0. Vocabulary of traces -/

/-- The data bytes read on `ch` in `es`, in order. -/
def rxData (ch : Chan) : List Ev → Bytes
  | [] => []
  | .recv c (.data d) :: es => (if c = ch then d.data.toList else []) ++ rxData ch es
  | _ :: es => rxData ch es

/-- The bytes written on `ch` in `es`, in order. -/
def txData (ch : Chan) : List Ev → Bytes
  | [] => []
  | .send c b :: es => (if c = ch then b.data.toList else []) ++ txData ch es
  | _ :: es => txData ch es

/-- The data pieces read on `ch` in `es`, as the reads returned them. -/
def rxPieces (ch : Chan) : List Ev → List ByteArray
  | [] => []
  | .recv c (.data d) :: es => (if c = ch then [d] else []) ++ rxPieces ch es
  | _ :: es => rxPieces ch es

/-- `es` are reads on `ch` only. -/
def Reads (ch : Chan) (es : List Ev) : Prop := ∀ e ∈ es, ∃ r, e = .recv ch r

/-- `es` are data reads on `ch` only. -/
def DataReads (ch : Chan) (es : List Ev) : Prop := ∀ e ∈ es, ∃ d, e = .recv ch (.data d)

theorem rxData_append (ch : Chan) (a b : List Ev) : rxData ch (a ++ b) = rxData ch a ++ rxData ch b := by
  induction a with
  | nil => rfl
  | cons e es ih =>
    cases e with
    | recv c r => cases r <;> simp [rxData, ih]
    | _ => simp [rxData, ih]

theorem txData_append (ch : Chan) (a b : List Ev) : txData ch (a ++ b) = txData ch a ++ txData ch b := by
  induction a with
  | nil => rfl
  | cons e es ih => cases e <;> simp [txData, ih]

theorem rxPieces_append (ch : Chan) (a b : List Ev) :
    rxPieces ch (a ++ b) = rxPieces ch a ++ rxPieces ch b := by
  induction a with
  | nil => rfl
  | cons e es ih =>
    cases e with
    | recv c r => cases r <;> simp [rxPieces, ih]
    | _ => simp [rxPieces, ih]

theorem reads_append {ch : Chan} {a b : List Ev} : Reads ch (a ++ b) ↔ Reads ch a ∧ Reads ch b := by
  simp only [Reads, List.mem_append]
  exact ⟨fun h => ⟨fun e he => h e (.inl he), fun e he => h e (.inr he)⟩,
    fun h e he => he.elim (h.1 e) (h.2 e)⟩

theorem dataReads_append {ch : Chan} {a b : List Ev} :
    DataReads ch (a ++ b) ↔ DataReads ch a ∧ DataReads ch b := by
  simp only [DataReads, List.mem_append]
  exact ⟨fun h => ⟨fun e he => h e (.inl he), fun e he => h e (.inr he)⟩,
    fun h e he => he.elim (h.1 e) (h.2 e)⟩

theorem reads_nil (ch : Chan) : Reads ch [] := fun _ h => absurd h (List.not_mem_nil)

theorem dataReads_nil (ch : Chan) : DataReads ch [] := fun _ h => absurd h (List.not_mem_nil)

theorem reads_one (ch : Chan) (r : Rx) : Reads ch [.recv ch r] := by
  intro e he; simp at he; exact ⟨r, he⟩

theorem dataReads_reads {ch : Chan} {es : List Ev} (h : DataReads ch es) : Reads ch es := by
  intro e he; obtain ⟨d, rfl⟩ := h e he; exact ⟨_, rfl⟩

theorem txData_reads {ch c : Chan} {es : List Ev} (h : Reads c es) : txData ch es = [] := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨r, rfl⟩ := h e (by simp)
    simp only [txData]
    exact ih (fun e' he' => h e' (by simp [he']))

theorem rxData_dataReads_pieces {ch : Chan} {es : List Ev} (h : DataReads ch es) :
    rxData ch es = (rxPieces ch es).flatMap (·.data.toList) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨d, rfl⟩ := h e (by simp)
    simp [rxData, rxPieces, ih (fun e' he' => h e' (by simp [he']))]

/-! ## 1. The model's effects -/

theorem sat_recv (ch : Chan) (sc : Bytes) (sni : Option Bytes) (ms : Nat) :
    Sat ((mLink ch sc sni).recv ms) (fun r es => ∃ x, es = [.recv ch x] ∧ r = x.result) := by
  apply Sat.mk
  intro w hw
  cases ch <;>
    exact ⟨hw, [_], rfl, _, rfl, rfl⟩

theorem sat_send (ch : Chan) (sc : Bytes) (sni : Option Bytes) (b : ByteArray) :
    Sat ((mLink ch sc sni).send b) (fun _ es => es = [.send ch b]) := by
  apply Sat.mk
  intro w hw
  exact ⟨hw, [_], rfl, rfl⟩

theorem sat_close (ch : Chan) (sc : Bytes) (sni : Option Bytes) :
    Sat ((mLink ch sc sni).close) (fun r es => es = [.close ch] ∧ r = .ok ()) := by
  apply Sat.mk
  intro w hw
  exact ⟨hw, [_], rfl, rfl, rfl⟩

theorem sat_limit (ch : Chan) (sc : Bytes) (sni : Option Bytes) (n : Nat) :
    Sat ((mLink ch sc sni).limit n) (fun r es => es = [] ∧ r = .ok ()) :=
  Sat.pure ⟨rfl, rfl⟩

theorem sat_monoMs : Sat (mops S).monoMs (fun r es => es = [] ∧ ∃ t, r = .ok t) := by
  intro w hw
  exact ⟨hw, [], (List.append_nil _).symm, rfl, _, rfl⟩

theorem sat_nowSecs : Sat (mops S).nowSecs (fun r es => es = [] ∧ ∃ t, r = .ok t) := by
  intro w hw
  exact ⟨hw, [], (List.append_nil _).symm, rfl, _, rfl⟩

theorem sat_warn (s : String) : Sat ((mops S).warn s) (fun r es => es = [] ∧ r = .ok ()) :=
  Sat.pure ⟨rfl, rfl⟩

theorem sat_logLine (l : Bytes) : Sat ((mops S).logLine l) (fun r es => es = [] ∧ r = .ok ()) :=
  Sat.pure ⟨rfl, rfl⟩

theorem sat_stat (p : Bytes) : Sat ((mops S).stat p) (fun r es => es = [] ∧ ∃ k, r = .ok k) := by
  intro w hw
  exact ⟨hw, [], (List.append_nil _).symm, rfl, _, rfl⟩

theorem sat_limitCall (c : LimCall) :
    Sat ((mops S).limit c) (fun r es => es = [] ∧ ∃ x, r = .ok x) := by
  intro w hw
  exact ⟨hw, [], (List.append_nil _).symm, rfl, _, rfl⟩

theorem sat_sleep (n : Nat) : Sat ((mops S).sleep n) (fun r es => es = [] ∧ r = .ok ()) := by
  intro w hw
  exact ⟨hw, [], (List.append_nil _).symm, rfl, rfl⟩

theorem sat_listDir (p : Bytes) : Sat ((mops S).listDir p) (fun _ es => es = []) := by
  intro w hw
  show Inv (mList S p w).2 ∧ ∃ es, (mList S p w).2.tr = w.tr ++ es ∧ es = []
  unfold mList
  simp only [mk, ExceptT.mk]
  split <;> exact ⟨hw, [], (List.append_nil _).symm, rfl⟩

theorem sat_whole (p : String) : Sat (mWhole S p) (fun _ es => es = []) := by
  intro w hw
  show Inv (mWhole S p w).2 ∧ ∃ es, (mWhole S p w).2.tr = w.tr ++ es ∧ es = []
  unfold mWhole
  simp only [mk, ExceptT.mk]
  split <;> exact ⟨hw, [], (List.append_nil _).symm, rfl⟩

/-- Closing ignores errors and appends exactly the close. -/
theorem sat_closeConn (ch : Chan) (sc : Bytes) (sni : Option Bytes) :
    Sat (closeConn (mLink ch sc sni)) (fun r es => es = [.close ch] ∧ r = .ok ()) := by
  unfold closeConn
  exact Sat.tryCatch (sat_close ch sc sni) (fun a es h => h)
    (fun e es h => by cases h.2)

theorem sat_sendB (ch : Chan) (sc : Bytes) (sni : Option Bytes) (b : Bytes) :
    Sat (sendB (mLink ch sc sni) b) (fun _ es => es = [.send ch (bytesOf b)]) :=
  sat_send ch sc sni _

theorem ba_eq_of_toList {a b : ByteArray} (h : a.data.toList = b.data.toList) : a = b := by
  cases a with
  | mk a => cases b with
    | mk b => congr 1; exact Array.ext' h

theorem reads_cons {ch : Chan} {e : Ev} {es : List Ev} :
    Reads ch (e :: es) ↔ (∃ r, e = .recv ch r) ∧ Reads ch es := by
  simp only [Reads, List.mem_cons]
  exact ⟨fun h => ⟨h e (.inl rfl), fun e' he => h e' (.inr he)⟩,
    fun h e' he => he.elim (fun h' => h' ▸ h.1) (h.2 e')⟩

theorem dataReads_cons {ch : Chan} {e : Ev} {es : List Ev} :
    DataReads ch (e :: es) ↔ (∃ d, e = .recv ch (.data d)) ∧ DataReads ch es := by
  simp only [DataReads, List.mem_cons]
  exact ⟨fun h => ⟨h e (.inl rfl), fun e' he => h e' (.inr he)⟩,
    fun h e' he => he.elim (fun h' => h' ▸ h.1) (h.2 e')⟩

/-! ## 2. Reading requests -/

/-- `es` are reads on `ch` that all returned data, except perhaps the last, which then did not
(a timeout, the peer closing, or an error). -/
def ReadsEnd (ch : Chan) (es : List Ev) : Prop :=
  ∃ D L, es = D ++ L ∧ DataReads ch D ∧ (L = [] ∨ ∃ x, L = [.recv ch x] ∧ ∀ d, x ≠ .data d)

theorem readsEnd_nil (ch : Chan) : ReadsEnd ch [] := ⟨[], [], rfl, dataReads_nil ch, .inl rfl⟩

theorem readsEnd_one (ch : Chan) (x : Rx) : ReadsEnd ch [.recv ch x] := by
  cases x with
  | data d => exact ⟨[.recv ch (.data d)], [], rfl, dataReads_cons.mpr ⟨⟨d, rfl⟩, dataReads_nil ch⟩, .inl rfl⟩
  | _ => exact ⟨[], [_], rfl, dataReads_nil ch, .inr ⟨_, rfl, fun d h => by cases h⟩⟩

theorem readsEnd_cons {ch : Chan} (d : ByteArray) {es : List Ev} (h : ReadsEnd ch es) :
    ReadsEnd ch (.recv ch (.data d) :: es) := by
  obtain ⟨D, L, rfl, hD, hL⟩ := h
  exact ⟨.recv ch (.data d) :: D, L, rfl, dataReads_cons.mpr ⟨⟨d, rfl⟩, hD⟩, hL⟩

theorem dataReads_readsEnd {ch : Chan} {es : List Ev} (h : DataReads ch es) : ReadsEnd ch es :=
  ⟨es, [], by simp, h, .inl rfl⟩

theorem readsEnd_reads {ch : Chan} {es : List Ev} (h : ReadsEnd ch es) : Reads ch es := by
  obtain ⟨D, L, rfl, hD, hL⟩ := h
  refine reads_append.mpr ⟨dataReads_reads hD, ?_⟩
  rcases hL with rfl | ⟨x, rfl, -⟩
  · exact reads_nil ch
  · exact reads_one ch x

/-- `readStep` only reads, and stops on the first buffer `connStep` does not say `readHead` for:
the buffer it returns is the one it started with followed by the data it read, every shorter one
(before each of its reads) was still `readHead`, and the step is `connStep`'s from position 0. -/
theorem sat_readStep (ch : Chan) (sc : Bytes) (sni : Option Bytes) (deadline mb : Nat) :
    ∀ fuel buf scan, NoEndBefore buf scan →
      Sat (readStep (mops S) (mLink ch sc sni) deadline mb fuel buf scan)
        (fun r es => ReadsEnd ch es ∧ ∀ v, r = .ok v → ∀ buf' s, v = some (buf', s) →
          buf'.data.toList = buf.data.toList ++ rxData ch es ∧ DataReads ch es ∧
          s = connStep buf' 0 mb ∧ (∀ k, s ≠ .readHead k) ∧
          ∀ j, j < es.length → ∀ b : ByteArray,
            b.data.toList = buf.data.toList ++ rxData ch (es.take j) →
            ∃ k, connStep b 0 mb = .readHead k) := by
  intro fuel
  induction fuel with
  | zero =>
    intro buf scan hk
    unfold readStep
    split
    · exact Sat.pure ⟨readsEnd_nil ch, fun v hv buf' s hs => by cases hv; cases hs⟩
    · rename_i s hs
      refine Sat.pure ⟨readsEnd_nil ch, fun v hv buf' s' hs' => ?_⟩
      cases hv; cases hs'
      refine ⟨by simp [rxData], dataReads_nil ch, connStep_incremental _ _ _ hk, ?_,
        fun j hj => by simp at hj⟩
      intro k hk'; exact hs k hk'
  | succ n ih =>
    intro buf scan hk
    unfold readStep
    split
    · rename_i k hrh
      refine Sat.bind (sat_monoMs S) (fun now es1 h1 => ?_)
        (fun e es1 h1 => by obtain ⟨_, t, ht⟩ := h1; cases ht)
      obtain ⟨rfl, t, ht⟩ := h1
      cases ht
      split
      · exact Sat.pure ⟨readsEnd_nil ch, fun v hv buf' s hs => by cases hv; cases hs⟩
      · refine Sat.bind (sat_recv ch sc sni _) (fun x es2 h2 => ?_) (fun e es2 h2 => ?_)
        · obtain ⟨rx, rfl, hrx⟩ := h2
          split
          · rename_i d
            have hk' := frame_needHead_append buf d scan mb k hk
              (connStep_readHead_inv buf scan mb k hrh).1
            refine Sat.mono (ih (buf ++ d) k hk') (fun r es3 h3 => ?_)
            obtain ⟨hr3, hv3⟩ := h3
            have hrxd : rx = .data d := by
              cases rx <;> simp_all [Rx.result]
            subst hrxd
            simp only [List.nil_append, List.singleton_append]
            refine ⟨readsEnd_cons _ hr3, fun v hv buf' s hs => ?_⟩
            obtain ⟨hb, hdr, hs0, hnr, hpre⟩ := hv3 v hv buf' s hs
            refine ⟨?_, dataReads_cons.mpr ⟨⟨d, rfl⟩, hdr⟩, hs0, hnr, ?_⟩
            · simp [hb, rxData, ba_append_toList]
            · intro j hj b hb'
              cases j with
              | zero =>
                refine ⟨k, ?_⟩
                have : b = buf := ba_eq_of_toList (by simpa [rxData] using hb')
                rw [this, ← connStep_incremental buf scan mb hk, hrh]
              | succ j =>
                refine hpre j (by simp at hj; omega) b ?_
                rw [hb']
                simp [rxData, ba_append_toList]
          · exact Sat.pure ⟨by simpa using readsEnd_one ch rx,
              fun v hv buf' s hs => by cases hv; cases hs⟩
        · obtain ⟨rx, rfl, _⟩ := h2
          exact ⟨by simpa using readsEnd_one ch rx, fun v hv => by cases hv⟩
    · rename_i hs
      refine Sat.pure ⟨readsEnd_nil ch, fun v hv buf' s' hs' => ?_⟩
      cases hv; cases hs'
      refine ⟨by simp [rxData], dataReads_nil ch, connStep_incremental _ _ _ hk, ?_,
        fun j hj => by simp at hj⟩
      intro k hk'; exact hs k hk'

/-- `readBody` only reads; when it returns a buffer, that is the one it started with followed by
the data it read, and it holds at least `need` bytes. -/
theorem sat_readBody (ch : Chan) (sc : Bytes) (sni : Option Bytes) (need ms : Nat) :
    ∀ fuel buf, Sat (readBody (mLink ch sc sni) need ms fuel buf)
      (fun r es => ReadsEnd ch es ∧ ∀ all, r = .ok (some all) →
        all.data.toList = buf.data.toList ++ rxData ch es ∧ DataReads ch es ∧ need ≤ all.size) := by
  intro fuel
  induction fuel with
  | zero =>
    intro buf
    unfold readBody
    split
    · exact Sat.pure ⟨readsEnd_nil ch, fun all h => by
        cases h; exact ⟨by simp [rxData], dataReads_nil ch, by omega⟩⟩
    · exact Sat.pure ⟨readsEnd_nil ch, fun all h => by cases h⟩
  | succ n ih =>
    intro buf
    unfold readBody
    split
    · exact Sat.pure ⟨readsEnd_nil ch, fun all h => by
        cases h; exact ⟨by simp [rxData], dataReads_nil ch, by omega⟩⟩
    · refine Sat.bind (sat_recv ch sc sni ms) (fun x es1 h1 => ?_) (fun e es1 h1 => ?_)
      · obtain ⟨rx, rfl, hrx⟩ := h1
        split
        · rename_i d
          have hrxd : rx = .data d := by cases rx <;> simp_all [Rx.result]
          subst hrxd
          refine Sat.mono (ih (buf ++ d)) (fun r es2 h2 => ?_)
          obtain ⟨hr2, hv2⟩ := h2
          simp only [List.singleton_append]
          refine ⟨readsEnd_cons _ hr2, fun all hall => ?_⟩
          obtain ⟨hb, hd, hn⟩ := hv2 all hall
          exact ⟨by simp [hb, rxData, ba_append_toList], dataReads_cons.mpr ⟨⟨d, rfl⟩, hd⟩, hn⟩
        · exact Sat.pure ⟨by simpa using readsEnd_one ch rx, fun all h => by cases h⟩
      · obtain ⟨rx, rfl, _⟩ := h1
        exact ⟨readsEnd_one ch rx, fun all h => by cases h⟩

/-- `bytesOf` keeps the bytes. -/
theorem bytesOf_toList (b : Bytes) : (bytesOf b).data.toList = b := by
  simp [bytesOf]

theorem bytesOf_append_ba (a : Bytes) (d : ByteArray) : bytesOf a ++ d = bytesOf (a ++ d.data.toList) :=
  ba_eq_of_toList (by simp [ba_append_toList, bytesOf_toList])

/-- `100 Continue` as written. -/
def continueEv (ch : Chan) : Ev := .send ch (bytesOf continueWire)

/-- `readChunked`: `100 Continue` at most once, first, and only when asked; then only reads.
When it hands over a body, every read returned data, and the decoder run over the first piece
followed by the data read ends the body `used` bytes in: the decoded bytes are the body, and what
follows is `rest`. -/
theorem sat_readChunked (ch : Chan) (sc : Bytes) (sni : Option Bytes) (limit : Nat) :
    ∀ fuel wants st total acc piece,
      Sat (readChunked (mLink ch sc sni) limit fuel wants st total acc piece)
        (fun r es => ∃ C R, es = C ++ R ∧ (C = [] ∨ (wants = true ∧ C = [continueEv ch])) ∧
          ReadsEnd ch R ∧ (∀ body rest, r = .ok (.ok body rest) →
            DataReads ch R ∧ ∃ used out,
              chunkFeed limit st total (piece.data.toList ++ rxData ch R) = (.done used, out) ∧
              (piece.data.toList ++ rxData ch R).drop used = rest.data.toList ∧
              body.data.toList = acc.data.toList ++ out) ∧
          ∀ code, r = .ok (.refused code) → DataReads ch R) := by
  intro fuel
  induction fuel with
  | zero =>
    intro wants st total acc piece
    unfold readChunked
    dsimp only
    generalize hcn : chunkNext limit st total piece = r
    obtain ⟨v, out⟩ := r
    cases v with
    | done rest =>
      refine Sat.pure ⟨[], [], rfl, .inl rfl, readsEnd_nil ch, fun body rest' h => ?_,
        fun _ h => by cases h⟩
      cases h
      obtain ⟨used, hf, hr⟩ := (chunkNext_spec limit st total piece).1 _ _ hcn
      refine ⟨dataReads_nil ch, used, out, by simpa [rxData] using hf, by simpa [rxData] using hr.symm, ?_⟩
      split <;> simp_all [ba_append_toList, bytesOf_toList]
    | refuse code => exact Sat.pure ⟨[], [], rfl, .inl rfl, readsEnd_nil ch, fun _ _ h => (by cases h),
      fun _ _ => dataReads_nil ch⟩
    | more st' t' => exact Sat.pure ⟨[], [], rfl, .inl rfl, readsEnd_nil ch, fun _ _ h => (by cases h),
      fun _ h => by cases h⟩
  | succ n ih =>
    intro wants st total acc piece
    unfold readChunked
    dsimp only
    generalize hcn : chunkNext limit st total piece = r
    obtain ⟨v, out⟩ := r
    cases v with
    | done rest =>
      refine Sat.pure ⟨[], [], rfl, .inl rfl, readsEnd_nil ch, fun body rest' h => ?_,
        fun _ h => by cases h⟩
      cases h
      obtain ⟨used, hf, hr⟩ := (chunkNext_spec limit st total piece).1 _ _ hcn
      refine ⟨dataReads_nil ch, used, out, by simpa [rxData] using hf, by simpa [rxData] using hr.symm, ?_⟩
      split <;> simp_all [ba_append_toList, bytesOf_toList]
    | refuse code => exact Sat.pure ⟨[], [], rfl, .inl rfl, readsEnd_nil ch, fun _ _ h => (by cases h),
      fun _ _ => dataReads_nil ch⟩
    | more st' t' =>
      dsimp only
      have hm := (chunkNext_spec limit st total piece).2.1 _ _ _ hcn
      have hrest : ∀ C : List Ev, (C = [] ∨ (wants = true ∧ C = [continueEv ch])) →
          Sat ((mLink ch sc sni).recv clientBodyTimeoutMs >>= fun x => (match x with | some (some d) => readChunked (mLink ch sc sni) limit n false st' t' (if out.isEmpty then acc else acc ++ bytesOf out) d | _ => pure ChunkedRead.gone))
            (fun r es => ∃ C' R, C ++ es = C' ++ R ∧ (C' = [] ∨ (wants = true ∧ C' = [continueEv ch])) ∧
              ReadsEnd ch R ∧ (∀ body rest, r = .ok (.ok body rest) →
                DataReads ch R ∧ ∃ used out,
                  chunkFeed limit st total (piece.data.toList ++ rxData ch R) = (.done used, out) ∧
                  (piece.data.toList ++ rxData ch R).drop used = rest.data.toList ∧
                  body.data.toList = acc.data.toList ++ out) ∧
              ∀ code, r = .ok (.refused code) → DataReads ch R) := by
        intro C hC
        refine Sat.bind (sat_recv ch sc sni _) (fun x es1 h1 => ?_) (fun e es1 h1 => ?_)
        · obtain ⟨rx, rfl, hrx⟩ := h1
          split
          · rename_i d
            have hrxd : rx = .data d := by cases rx <;> simp_all [Rx.result]
            subst hrxd
            refine Sat.mono (ih false st' t' _ d) (fun r es2 h2 => ?_)
            obtain ⟨C2, R2, rfl, hC2, hR2, hv2, hrf2⟩ := h2
            have hC2e : C2 = [] := by rcases hC2 with h | ⟨h, _⟩; exact h; cases h
            subst hC2e
            refine ⟨C, .recv ch (.data d) :: R2, by simp, hC, readsEnd_cons _ hR2,
              fun body rest hr => ?_, fun code hr => dataReads_cons.mpr ⟨⟨d, rfl⟩, hrf2 code hr⟩⟩
            obtain ⟨hd2, used, out2, hf2, hdrop, hbody⟩ := hv2 body rest hr
            refine ⟨dataReads_cons.mpr ⟨⟨d, rfl⟩, hd2⟩, piece.data.toList.length + used, out ++ out2, ?_, ?_, ?_⟩
            · have happ := chunkFeed_append limit st total piece.data.toList
                (d.data.toList ++ rxData ch R2) st' t' out hm
              rw [hf2] at happ
              simpa [rxData, BodyStep.after] using happ
            · simp only [rxData, if_pos rfl] at hdrop ⊢
              rw [List.drop_append]
              have h1 : List.drop (piece.data.toList.length + used) piece.data.toList = [] :=
                List.drop_eq_nil_of_le (by omega)
              rw [h1, List.nil_append, Nat.add_sub_cancel_left]
              exact hdrop
            · rw [hbody]
              split <;> simp_all [ba_append_toList, bytesOf_toList]
          · exact Sat.pure ⟨C, [.recv ch rx], by simp, hC, readsEnd_one ch rx, fun _ _ h => (by cases h),
            fun _ h => by cases h⟩
        · obtain ⟨rx, rfl, _⟩ := h1
          exact ⟨C, [.recv ch rx], rfl, hC, readsEnd_one ch rx, fun _ _ h => (by cases h),
            fun _ h => by cases h⟩
      split
      · rename_i hw
        refine Sat.bind (sat_sendB ch sc sni continueWire) (fun _ es1 h1 => ?_)
          (fun e es1 h1 => ⟨es1, [], by simp, .inr ⟨hw, by rw [h1]; rfl⟩, readsEnd_nil ch,
            fun _ _ h => (by cases h), fun _ h => by cases h⟩)
        subst h1
        exact hrest [continueEv ch] (.inr ⟨hw, rfl⟩)
      · exact Sat.mono (hrest [] (.inl rfl)) (fun r es h => by simpa using h)

/-! ## 3. Answers -/

/-- The `Date` value is the `httpDate` of the second asked for (the cache holds the `httpDate` of
its second). -/
theorem sat_dateFor (now : Int) :
    Sat (dateFor (mops S) now) (fun r es => es = [] ∧ r = .ok (httpDate now)) := by
  intro w hw
  unfold dateFor
  rw [run_bind]
  show _ ∧ _
  by_cases h : w.dc.1 = now
  · have : (run ((mops S).dateCache) w) = (.ok w.dc, w) := rfl
    rw [this]
    simp only
    rw [if_pos (by simp [h])]
    refine ⟨hw, [], (List.append_nil _).symm, rfl, ?_⟩
    show Except.ok w.dc.2 = _
    rw [hw, h]
  · have : (run ((mops S).dateCache) w) = (.ok w.dc, w) := rfl
    rw [this]
    simp only
    rw [if_neg (by simp [h])]
    exact ⟨rfl, [], (List.append_nil _).symm, rfl, rfl⟩

theorem sat_baseHeadersNow (cx : Shell.Ctx) :
    Sat (baseHeadersNow (mops S) cx) (fun r es => es = [] ∧ ∃ t, r = .ok (baseHeaders cx.http.serverTokens (httpDate t))) := by
  unfold baseHeadersNow baseHeadersAt
  refine Sat.bind (sat_nowSecs S) (fun now es1 h1 => ?_) (fun e es1 h1 => by obtain ⟨_, t, ht⟩ := h1; cases ht)
  obtain ⟨rfl, t, ht⟩ := h1
  cases ht
  refine Sat.bind (sat_dateFor S now) (fun d es2 h2 => ?_) (fun e es2 h2 => by cases h2.2)
  obtain ⟨rfl, hd⟩ := h2
  cases hd
  exact Sat.pure ⟨rfl, now, rfl⟩

theorem sat_baseHeadersAt (cx : Shell.Ctx) (now : Int) :
    Sat (baseHeadersAt (mops S) cx now) (fun r es => es = [] ∧ r = .ok (baseHeaders cx.http.serverTokens (httpDate now))) := by
  unfold baseHeadersAt
  refine Sat.bind (sat_dateFor S now) (fun d es2 h2 => ?_) (fun e es2 h2 => by cases h2.2)
  obtain ⟨rfl, hd⟩ := h2
  cases hd
  exact Sat.pure ⟨rfl, rfl⟩

/-- A final response head as the server writes it: it carries `Date` (the IMF-fixdate of a
second of the server's clock) and the server's `Connection` field, which says `keep-alive` only
when keep-alive is on and the request allows it (`canKeep`). -/
structure HeadOk (canKeep : Bool) (fs : List (Bytes × Bytes)) (hk : Bool) : Prop where
  date : ∃ t, (b!"Date", httpDate t) ∈ fs
  server : ∃ v, (b!"Server", v) ∈ fs
  conn : connHeader hk ∈ fs
  keep : hk = true → canKeep = true

/-- Interim responses as written to a client speaking HTTP/1.`minor`: none, or 1xx heads, and only
when the client is not HTTP/1.0. -/
def Interims (minor : Nat) (b : Bytes) : Prop :=
  b = [] ∨ (minor ≠ 0 ∧ ∃ l : List (Nat × List (Bytes × Bytes)),
    b = l.flatMap (fun x => renderHead x.1 x.2) ∧ ∀ x ∈ l, 100 ≤ x.1 ∧ x.1 < 200)

/-- The bytes of an in-memory answer are a head with the base fields and the post fields, then
content. -/
theorem simpleWire_shape (head : Bool) (code : Nat) (pre : List (Bytes × Bytes)) (ct body : Bytes)
    (post : List (Bytes × Bytes)) :
    ∃ fs b, simpleWire head code pre ct body post = renderHead code fs ++ b ∧
      (∀ x ∈ pre, x ∈ fs) ∧ (∀ x ∈ post, x ∈ fs) := by
  unfold simpleWire
  split
  · exact ⟨pre ++ post, [], by simp, fun x hx => List.mem_append.mpr (.inl hx),
      fun x hx => List.mem_append.mpr (.inr hx)⟩
  · split
    · exact ⟨pre ++ [(b!"Content-Length", b!"0")] ++ post, [], by simp,
        fun x hx => by simp [hx], fun x hx => by simp [hx]⟩
    · exact ⟨_, _, rfl, fun x hx => by simp [hx], fun x hx => by simp [hx]⟩

theorem baseHeaders_ok (tok : Bool) (t : Int) (fs : List (Bytes × Bytes))
    (h : ∀ x ∈ baseHeaders tok (httpDate t), x ∈ fs) :
    (∃ t, (b!"Date", httpDate t) ∈ fs) ∧ ∃ v, (b!"Server", v) ∈ fs :=
  ⟨⟨t, h _ (by simp [baseHeaders])⟩, ⟨serverName tok, h _ (by simp [baseHeaders])⟩⟩

/-- `sendSimple` writes one in-memory response: a head that is `HeadOk` with `Connection` saying
`keep`, then content; it keeps the connection exactly when `keep`. -/
theorem sat_sendSimple (ch : Chan) (sc : Bytes) (sni : Option Bytes) (cx : Shell.Ctx) (head keep : Bool)
    (code : Nat) (ct body : Bytes) (extra : List (Bytes × Bytes)) (canKeep : Bool)
    (hk : keep = true → canKeep = true) :
    Sat (sendSimple (mops S) cx (mLink ch sc sni) head keep code ct body extra)
      (fun r es => es.length = 1 ∧ (∃ b, es = [.send ch b]) ∧
        ∃ fs b, txData ch es = renderHead code fs ++ b ∧ HeadOk canKeep fs keep ∧
          ∀ o, r = .ok o → o.keep = keep ∧ o.status = code) := by
  unfold sendSimple
  refine Sat.bind (sat_baseHeadersNow S cx) (fun base es1 h1 => ?_) (fun e es1 h1 => by obtain ⟨_, t, ht⟩ := h1; cases ht)
  obtain ⟨rfl, t, ht⟩ := h1
  cases ht
  obtain ⟨fs, b, hw, hpre, hpost⟩ := simpleWire_shape head code
    (baseHeaders cx.http.serverTokens (httpDate t)) ct body (extra ++ [connHeader keep])
  refine Sat.bind (sat_sendB ch sc sni _) (fun _ es2 h2 => ?_) (fun e es2 h2 => ?_)
  · subst h2
    refine Sat.pure ⟨rfl, ⟨_, rfl⟩, fs, b, ?_, ?_, fun o ho => by cases ho; exact ⟨rfl, rfl⟩⟩
    · simp [txData, bytesOf_toList, hw]
    · obtain ⟨hd, hs⟩ := baseHeaders_ok _ t fs hpre
      exact ⟨hd, hs, hpost _ (by simp), hk⟩
  · subst h2
    refine ⟨rfl, ⟨_, rfl⟩, fs, b, ?_, ?_, fun o ho => by cases ho⟩
    · simp [txData, bytesOf_toList, hw]
    · obtain ⟨hd, hs⟩ := baseHeaders_ok _ t fs hpre
      exact ⟨hd, hs, hpost _ (by simp), hk⟩

/-- nginx's error page: a `HeadOk` head with `Connection: close`, and the connection is closed. -/
theorem sat_sendErrorPage (ch : Chan) (sc : Bytes) (sni : Option Bytes) (cx : Shell.Ctx) (head : Bool)
    (code : Nat) (canKeep : Bool) :
    Sat (sendErrorPage (mops S) cx (mLink ch sc sni) head code)
      (fun r es => es.length = 1 ∧ (∃ b, es = [.send ch b]) ∧
        ∃ fs b, txData ch es = renderHead code fs ++ b ∧ HeadOk canKeep fs false ∧
          ∀ o, r = .ok o → o.keep = false ∧ o.status = code) :=
  sat_sendSimple S ch sc sni cx head false code _ _ [] canKeep (fun h => by cases h)

/-! ## 4. What answering one request writes -/

/-- No read and no close on `ch`. -/
def NoIn (ch : Chan) (es : List Ev) : Prop := ∀ e ∈ es, (∀ r, e ≠ .recv ch r) ∧ e ≠ .close ch

/-- Only writes on `ch`. -/
def Sends (ch : Chan) (es : List Ev) : Prop := ∀ e ∈ es, ∃ b, e = .send ch b

/-- The connection may stay open after the answer `r` only if its head said `keep-alive`. -/
def KeepOK (r : Except IO.Error Out) (hk : Bool) : Prop := ∀ o, r = .ok o → o.keep = true → hk = true

/-- What answering one request wrote on `ch`, as the client reads it: interim responses (1xx,
never to HTTP/1.0), then either nothing more (`return 444`, or a failure before the head), or a
final head that carries `Date`, `Server` and the server's `Connection` field, then content. The
connection stays open (`keepOK`) only after a head that said `keep-alive`, which it says only when
keep-alive is on and the request allows it (`canKeep`). Nothing is read or closed meanwhile. -/
def Answered (ch : Chan) (minor : Nat) (canKeep : Bool) (keepOK : Bool → Prop) (es : List Ev) :
    Prop :=
  NoIn ch es ∧ ∃ ints, Interims minor ints ∧
    ((txData ch es = ints ∧ keepOK false) ∨
     ∃ code fs body hk, txData ch es = ints ++ renderHead code fs ++ body ∧ HeadOk canKeep fs hk ∧
       keepOK hk)

/-- Upstream events: connections and everything on an upstream channel. -/
def Ev.isUp : Ev → Bool
  | .recv (.up _) _ => true
  | .send (.up _) _ => true
  | .close (.up _) => true
  | .connect _ _ => true
  | .connectFail _ => true
  | _ => false

def upOnly (es : List Ev) : List Ev := es.filter Ev.isUp

/-- What one answer did upstream: nothing, one failed connection attempt, or one connection on
which exactly one request was written, then only reads, then the close. -/
def UpShape (es : List Ev) : Prop :=
  upOnly es = [] ∨ (∃ up, upOnly es = [.connectFail up]) ∨
  ∃ up i b R, upOnly es = .connect up i :: .send (.up i) b :: (R ++ [.close (.up i)]) ∧ Reads (.up i) R

/-- A channel of the client. -/
def ClientCh (ch : Chan) : Prop := ∀ i, ch ≠ .up i

theorem noIn_append {ch : Chan} {a b : List Ev} : NoIn ch (a ++ b) ↔ NoIn ch a ∧ NoIn ch b := by
  simp only [NoIn, List.mem_append]
  exact ⟨fun h => ⟨fun e he => h e (.inl he), fun e he => h e (.inr he)⟩,
    fun h e he => he.elim (h.1 e) (h.2 e)⟩

theorem sends_append {ch : Chan} {a b : List Ev} : Sends ch (a ++ b) ↔ Sends ch a ∧ Sends ch b := by
  simp only [Sends, List.mem_append]
  exact ⟨fun h => ⟨fun e he => h e (.inl he), fun e he => h e (.inr he)⟩,
    fun h e he => he.elim (h.1 e) (h.2 e)⟩

theorem sends_nil (ch : Chan) : Sends ch [] := fun _ h => absurd h List.not_mem_nil

theorem sends_one (ch : Chan) (b : ByteArray) : Sends ch [.send ch b] := by
  intro e he; simp at he; exact ⟨b, he⟩

theorem sends_noIn {ch : Chan} {es : List Ev} (h : Sends ch es) : NoIn ch es := by
  intro e he
  obtain ⟨b, rfl⟩ := h e he
  exact ⟨fun r h => (by cases h), fun h => (by cases h)⟩

theorem upOnly_append (a b : List Ev) : upOnly (a ++ b) = upOnly a ++ upOnly b := by
  simp [upOnly, List.filter_append]

theorem upOnly_sends {ch : Chan} (hc : ClientCh ch) {es : List Ev} (h : Sends ch es) : upOnly es = [] := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨b, rfl⟩ := h e (by simp)
    have := ih (fun e' he' => h e' (by simp [he']))
    cases ch with
    | up i => exact absurd rfl (hc i)
    | _ => simpa [upOnly, Ev.isUp] using this

theorem upShape_nil {es : List Ev} (h : upOnly es = []) : UpShape es := .inl h

theorem interims_nil (minor : Nat) : Interims minor [] := .inl rfl

theorem interims_append {minor : Nat} {a b : Bytes} (ha : Interims minor a) (hb : Interims minor b) :
    Interims minor (a ++ b) := by
  rcases ha with rfl | ⟨hm, la, rfl, hla⟩
  · simpa using hb
  rcases hb with rfl | ⟨_, lb, rfl, hlb⟩
  · exact .inr ⟨hm, la, by simp, hla⟩
  · refine .inr ⟨hm, la ++ lb, by simp, fun x hx => ?_⟩
    rcases List.mem_append.mp hx with h | h
    · exact hla x h
    · exact hlb x h

theorem keepAfter_canKeep {ka : Nat} {req : Request} {code : Nat} {c : Bool}
    (h : keepAfter ka req code c = true) : (ka != 0 && req.keepAlive) = true := by
  obtain ⟨h1, h2, -, -⟩ := (keepAfter_spec ka req code c).1.mp h
  simp [h1, h2]

theorem keepAfter_mono {ka : Nat} {req : Request} {code : Nat} {c c' : Bool}
    (h : keepAfter ka req code c = true) (hc : c = true → c' = true) : keepAfter ka req code c' = true := by
  obtain ⟨h1, h2, h3, h4⟩ := (keepAfter_spec ka req code c).1.mp h
  exact (keepAfter_spec ka req code c').1.mpr ⟨h1, h2, h3, hc h4⟩

/-- An answer that is one head and then only writes. -/
theorem answered_head {ch : Chan} {minor : Nat} {canKeep : Bool} {keepOK : Bool → Prop}
    {code : Nat} {fs : List (Bytes × Bytes)} {hk : Bool} {b : Bytes} {rest : List Ev}
    (hh : HeadOk canKeep fs hk) (hkp : keepOK hk) (hs : Sends ch rest) :
    Answered ch minor canKeep keepOK (.send ch (bytesOf (renderHead code fs ++ b)) :: rest) :=
  ⟨sends_noIn (fun e he => by
      rcases List.mem_cons.mp he with rfl | h
      · exact ⟨_, rfl⟩
      · exact hs e h),
    [], interims_nil minor, .inr ⟨code, fs, b ++ txData ch rest, hk, by simp [txData, bytesOf_toList], hh, hkp⟩⟩

theorem sat_sendSimple_ch (ch : Chan) (sc : Bytes) (sni : Option Bytes) (cx : Shell.Ctx)
    (head keep : Bool) (code : Nat) (ct body : Bytes) (extra : List (Bytes × Bytes)) (minor : Nat)
    (canKeep : Bool) (hk : keep = true → canKeep = true) :
    Sat (sendSimple (mops S) cx (mLink ch sc sni) head keep code ct body extra)
      (fun r es => Sends ch es ∧ Answered ch minor canKeep (KeepOK r) es ∧
        ∀ o, r = .ok o → o.keep = keep ∧ o.status = code) := by
  refine Sat.mono (sat_sendSimple S ch sc sni cx head keep code ct body extra canKeep hk) ?_
  intro r es ⟨_, ⟨b, hb⟩, fs, b', htx, hh, ho⟩
  subst hb
  refine ⟨sends_one ch b, ⟨sends_noIn (sends_one ch b), [], interims_nil _, .inr ⟨code, fs, b', keep,
    by simpa using htx, hh, fun o hr hko => ?_⟩⟩, ho⟩
  obtain ⟨h1, -⟩ := ho o hr
  rw [← h1]; exact hko

theorem sat_sendErrorPage_ch (ch : Chan) (sc : Bytes) (sni : Option Bytes) (cx : Shell.Ctx)
    (head : Bool) (code minor : Nat) (canKeep : Bool) :
    Sat (sendErrorPage (mops S) cx (mLink ch sc sni) head code)
      (fun r es => Sends ch es ∧ Answered ch minor canKeep (KeepOK r) es ∧
        ∀ o, r = .ok o → o.keep = false ∧ o.status = code) :=
  sat_sendSimple_ch S ch sc sni cx head false code _ _ [] minor canKeep (fun h => by cases h)

/-! ### Files -/

theorem sat_skipFile (h : FileH M) (hr : ∀ n, Sat (h.read n) (fun _ es => es = [])) :
    ∀ fuel left, Sat (skipFile h fuel left) (fun _ es => es = []) := by
  intro fuel
  induction fuel with
  | zero => intro left; exact Sat.pure rfl
  | succ n ih =>
    intro left
    unfold skipFile
    split
    · exact Sat.pure rfl
    · refine Sat.bind (hr _) (fun c es1 h1 => ?_) (fun e es1 h1 => by simpa using h1)
      subst h1
      split
      · exact Sat.pure rfl
      · exact Sat.mono (ih _) (fun r es h => by simpa using h)

theorem sat_sendPieces (ch : Chan) (sc : Bytes) (sni : Option Bytes) (h : FileH M)
    (hr : ∀ n, Sat (h.read n) (fun _ es => es = [])) :
    ∀ fuel left, Sat (sendPieces (mLink ch sc sni) h fuel left) (fun _ es => Sends ch es) := by
  intro fuel
  induction fuel with
  | zero => intro left; exact Sat.pure (sends_nil ch)
  | succ n ih =>
    intro left
    unfold sendPieces
    split
    · exact Sat.pure (sends_nil ch)
    · refine Sat.bind (hr _) (fun c es1 h1 => ?_) (fun e es1 h1 => by subst h1; exact sends_nil ch)
      subst h1
      split
      · exact Sat.pure (sends_nil ch)
      · dsimp only
        refine Sat.bind (sat_send ch sc sni _) (fun _ es2 h2 => ?_)
          (fun e es2 h2 => by subst h2; simpa using sends_one ch _)
        subst h2
        exact Sat.mono (ih _) (fun r es h => by
          simpa using sends_append.mpr ⟨sends_one ch _, h⟩)

theorem sat_mRead (n : Nat) : Sat (mRead S n) (fun _ es => es = []) := by
  intro w hw
  show Inv (mRead S n w).2 ∧ ∃ es, (mRead S n w).2.tr = w.tr ++ es ∧ es = []
  unfold mRead
  simp only [mk, ExceptT.mk]
  split <;> exact ⟨hw, [], (List.append_nil _).symm, rfl⟩

theorem sat_openFile (p : String) :
    Sat ((mops S).openFile p) (fun r es => es = [] ∧ ∀ h, r = .ok h → h = { read := mRead S }) := by
  intro w hw
  show Inv (mOpen S p w).2 ∧ ∃ es, (mOpen S p w).2.tr = w.tr ++ es ∧ es = [] ∧
    ∀ h, (mOpen S p w).1 = .ok h → h = { read := mRead S }
  unfold mOpen
  simp only [mk, ExceptT.mk]
  split
  · exact ⟨hw, [], (List.append_nil _).symm, rfl, fun h hh => by cases hh⟩
  · exact ⟨hw, [], (List.append_nil _).symm, rfl, fun h hh => by cases hh; rfl⟩

theorem sat_sendFileRange (ch : Chan) (sc : Bytes) (sni : Option Bytes) (path : String) (off len : Nat) :
    Sat (sendFileRange (mops S) (mLink ch sc sni) path off len) (fun _ es => Sends ch es) := by
  unfold sendFileRange
  refine Sat.bind (sat_openFile S path) (fun h es1 h1 => ?_) (fun e es1 h1 => by rw [h1.1]; exact sends_nil ch)
  obtain ⟨rfl, hh⟩ := h1
  cases hh h rfl
  refine Sat.bind (sat_skipFile _ (sat_mRead S) _ _) (fun _ es2 h2 => ?_) (fun e es2 h2 => by subst h2; exact sends_nil ch)
  subst h2
  refine Sat.bind (sat_sendPieces ch sc sni _ (sat_mRead S) _ _) (fun _ es3 h3 => ?_) (fun e es3 h3 => by simpa using h3)
  exact Sat.pure (by simpa using h3)

theorem sat_gzipFile (p : String) (size : Nat) (mtime : Int) (level : Nat) :
    Sat ((mops S).gzipFile p size mtime level) (fun _ es => es = []) := by
  show Sat (do let d ← mWhole S p; Pure.pure (S.gzip d level)) _
  refine Sat.bind (sat_whole S p) (fun d es1 h1 => ?_) (fun e es1 h1 => h1)
  subst h1
  exact Sat.pure rfl

theorem sat_readWhole (p : String) (size : Nat) (mtime : Int) :
    Sat ((mops S).readWhole p size mtime) (fun _ es => es = []) := sat_whole S p

theorem sat_readPieces (h : FileH M) (hr : ∀ n, Sat (h.read n) (fun _ es => es = [])) :
    ∀ fuel left acc, Sat (readPieces h fuel left acc) (fun _ es => es = []) := by
  intro fuel
  induction fuel with
  | zero => intro left acc; exact Sat.pure rfl
  | succ n ih =>
    intro left acc
    unfold readPieces
    split
    · exact Sat.pure rfl
    · refine Sat.bind (hr _) (fun c es1 h1 => ?_) (fun e es1 h1 => by simpa using h1)
      subst h1
      split
      · exact Sat.pure rfl
      · exact Sat.mono (ih _ _) (fun r es h => by simpa using h)

theorem sat_readFileRange (path : String) (off len : Nat) :
    Sat (readFileRange (mops S) path off len) (fun _ es => es = []) := by
  unfold readFileRange
  refine Sat.bind (sat_openFile S path) (fun h es1 h1 => ?_) (fun e es1 h1 => h1.1)
  obtain ⟨rfl, hh⟩ := h1
  cases hh h rfl
  refine Sat.bind (sat_skipFile _ (sat_mRead S) _ _) (fun _ es2 h2 => ?_) (fun e es2 h2 => by simpa using h2)
  subst h2
  exact Sat.mono (sat_readPieces _ (sat_mRead S) _ _ _) (fun r es h => by simpa using h)

theorem sat_readParts (path : String) :
    ∀ ps, Sat (readParts (mops S) path ps) (fun _ es => es = []) := by
  intro ps
  induction ps with
  | nil => exact Sat.pure rfl
  | cons p ps ih =>
    unfold readParts
    refine Sat.bind (sat_readFileRange S path _ _) (fun d es1 h1 => ?_) (fun e es1 h1 => h1)
    subst h1
    refine Sat.bind ih (fun ds es2 h2 => ?_) (fun e es2 h2 => by simpa using h2)
    subst h2
    exact Sat.pure rfl

theorem sat_boundarySeq : Sat (mops S).boundarySeq (fun r es => es = [] ∧ ∃ k, r = .ok k) := by
  intro w hw
  exact ⟨hw, [], (List.append_nil _).symm, rfl, _, rfl⟩

theorem sat_setBoundarySeq (k : Nat) :
    Sat ((mops S).setBoundarySeq k) (fun r es => es = [] ∧ r = .ok ()) := by
  intro w hw
  exact ⟨hw, [], (List.append_nil _).symm, rfl, rfl⟩

/-- A multipart answer: one `HeadOk` head (the base fields, the multipart fields, the plan's, and
`Connection`) with its body in one write, or what `whole` does. -/
theorem sat_sendMultipart (ch : Chan) (sc : Bytes) (sni : Option Bytes) (cx : Shell.Ctx)
    (req : Request) (pathS : String) (base : List (Bytes × Bytes)) (mime : Bytes) (fsize : Nat)
    (hs : List (Bytes × Bytes)) (ps : List (Nat × Nat)) (sendBody : Bool) (whole : M Out) (now : Int)
    (hb : ∀ x ∈ baseHeaders cx.http.serverTokens (httpDate now), x ∈ base)
    (hw : Sat whole (fun r es => Sends ch es ∧
        Answered ch req.minor (cx.http.keepaliveTimeout != 0 && req.keepAlive) (KeepOK r) es)) :
    Sat (sendMultipart (mops S) cx (mLink ch sc sni) req pathS base mime fsize hs ps sendBody whole)
      (fun r es => Sends ch es ∧
        Answered ch req.minor (cx.http.keepaliveTimeout != 0 && req.keepAlive) (KeepOK r) es) := by
  unfold sendMultipart
  refine Sat.bind (sat_readParts S pathS ps) (fun datas es3 h3 => ?_)
    (fun e es3 h3 => by
      subst h3
      exact ⟨sends_nil ch, sends_noIn (sends_nil ch), [], interims_nil _, .inl ⟨rfl, fun o ho => by cases ho⟩⟩)
  subst h3
  refine Sat.bind (sat_boundarySeq S) (fun seed es4 h4 => ?_)
    (fun e es4 h4 => by obtain ⟨_, k, hk⟩ := h4; cases hk)
  obtain ⟨rfl, -⟩ := h4
  split
  · rename_i k fs mbody hma
    refine Sat.bind (sat_setBoundarySeq S _) (fun _ es5 h5 => ?_) (fun e es5 h5 => by cases h5.2)
    obtain ⟨rfl, -⟩ := h5
    have hh : HeadOk (cx.http.keepaliveTimeout != 0 && req.keepAlive)
        (base ++ fs ++ hs ++ [connHeader (keepAfter cx.http.keepaliveTimeout req 206 true)])
        (keepAfter cx.http.keepaliveTimeout req 206 true) :=
      ⟨⟨now, by simp only [List.mem_append]; exact .inl (.inl (.inl (hb _ (by simp [baseHeaders]))))⟩,
        ⟨serverName cx.http.serverTokens, by
          simp only [List.mem_append]; exact .inl (.inl (.inl (hb _ (by simp [baseHeaders]))))⟩,
        by simp, keepAfter_canKeep⟩
    refine Sat.bind (sat_sendB ch sc sni _) (fun _ es6 h6 => ?_) (fun e es6 h6 => ?_)
    · subst h6
      refine Sat.pure ⟨by simpa using sends_one ch _, ?_⟩
      have := answered_head (minor := req.minor) (code := 206) (b := if sendBody then mbody else []) hh
        (keepOK := KeepOK (.ok { status := 206, sent := (if sendBody then mbody.length else 0), keep := keepAfter cx.http.keepaliveTimeout req 206 true }))
        (fun o ho hk => by cases ho; exact hk) (sends_nil ch)
      simpa using this
    · subst h6
      refine ⟨by simpa using sends_one ch _, ?_⟩
      have := answered_head (minor := req.minor) (code := 206) (b := if sendBody then mbody else []) hh
        (keepOK := KeepOK (.error e)) (fun o ho hk => by cases ho) (sends_nil ch)
      simpa using this
  · exact Sat.mono hw (fun r es h => by simpa using h)

/-- A file answer for the plan of `preq`: one head that is `HeadOk`, then the file's bytes (or
what `whole` does, for a multipart answer whose file changed); the connection stays open only if
that head said so. -/
theorem sat_sendFileAs (ch : Chan) (sc : Bytes) (sni : Option Bytes) (cx : Shell.Ctx) (req preq : Request)
    (path : Bytes) (size : Nat) (mtime : Int) (eff : Settings) (err : Option (Nat × List (Bytes × Bytes)))
    (whole : M Out)
    (hw : Sat whole (fun r es => Sends ch es ∧
        Answered ch req.minor (cx.http.keepaliveTimeout != 0 && req.keepAlive) (KeepOK r) es)) :
    Sat (sendFileAs (mops S) cx (mLink ch sc sni) req preq path size mtime eff err whole)
      (fun r es => Sends ch es ∧
        Answered ch req.minor (cx.http.keepaliveTimeout != 0 && req.keepAlive) (KeepOK r) es) := by
  unfold sendFileAs
  dsimp only
  split
  · exact Sat.mono (sat_sendErrorPage_ch S ch sc sni cx _ 500 req.minor _) (fun r es h => ⟨h.1, h.2.1⟩)
  · rename_i pathS hp
    refine Sat.bind (sat_nowSecs S) (fun now es1 h1 => ?_) (fun e es1 h1 => by obtain ⟨_, t, ht⟩ := h1; cases ht)
    obtain ⟨rfl, t, ht⟩ := h1
    cases ht
    refine Sat.bind (sat_baseHeadersAt S cx now) (fun base es2 h2 => ?_) (fun e es2 h2 => by cases h2.2)
    obtain ⟨rfl, hb⟩ := h2
    cases hb
    split
    · rename_i level hdrs sendBody hplan
      refine Sat.bind (sat_gzipFile S pathS size mtime level) (fun z es3 h3 => ?_)
        (fun e es3 h3 => by
          subst h3
          exact ⟨sends_nil ch, sends_noIn (sends_nil ch), [], interims_nil _, .inl ⟨rfl, fun o ho => by cases ho⟩⟩)
      subst h3
      have hh : HeadOk (cx.http.keepaliveTimeout != 0 && req.keepAlive)
          (baseHeaders cx.http.serverTokens (httpDate now) ++ hdrs z.size ++
            [connHeader (keepAfter cx.http.keepaliveTimeout req 200 true)])
          (keepAfter cx.http.keepaliveTimeout req 200 true) := by
        exact ⟨⟨now, by simp [baseHeaders]⟩, ⟨serverName cx.http.serverTokens, by simp [baseHeaders]⟩,
          by simp, keepAfter_canKeep⟩
      refine Sat.bind (sat_sendB ch sc sni _) (fun _ es4 h4 => ?_) (fun e es4 h4 => ?_)
      · subst h4
        split
        · refine Sat.bind (sat_send ch sc sni z) (fun _ es5 h5 => ?_) (fun e es5 h5 => ?_)
          · subst h5
            refine Sat.pure ⟨by simpa using sends_append.mpr ⟨sends_one ch _, sends_one ch _⟩, ?_⟩
            have := answered_head (minor := req.minor) (code := 200) (b := []) hh
              (keepOK := KeepOK (.ok { status := 200, sent := z.size, keep := keepAfter cx.http.keepaliveTimeout req 200 true }))
              (fun o ho hk => by cases ho; exact hk) (sends_one ch z)
            simpa using this
          · subst h5
            refine ⟨by simpa using sends_append.mpr ⟨sends_one ch _, sends_one ch _⟩, ?_⟩
            have := answered_head (minor := req.minor) (code := 200) (b := []) hh
              (keepOK := KeepOK (.error e)) (fun o ho hk => by cases ho) (sends_one ch z)
            simpa using this
        · refine Sat.pure ⟨by simpa using sends_one ch _, ?_⟩
          have := answered_head (minor := req.minor) (code := 200) (b := []) hh
            (keepOK := KeepOK (.ok { status := 200, sent := 0, keep := keepAfter cx.http.keepaliveTimeout req 200 true }))
            (fun o ho hk => by cases ho; exact hk) (sends_nil ch)
          simpa using this
      · subst h4
        refine ⟨by simpa using sends_one ch _, ?_⟩
        have := answered_head (minor := req.minor) (code := 200) (b := []) hh
          (keepOK := KeepOK (.error e)) (fun o ho hk => by cases ho) (sends_nil ch)
        simpa using this
    · rename_i code ex hplan
      exact Sat.mono (sat_sendSimple_ch S ch sc sni cx _ _ code _ _ ex req.minor _ keepAfter_canKeep)
        (fun r es h => ⟨h.1, h.2.1⟩)
    · rename_i mime fsize hs ps sendBody hplan
      exact sat_sendMultipart S ch sc sni cx req pathS _ mime fsize hs ps sendBody whole now
        (fun x hx => hx) hw
    · rename_i st hs body hplan
      have hh : ∀ c, HeadOk (cx.http.keepaliveTimeout != 0 && req.keepAlive)
          (baseHeaders cx.http.serverTokens (httpDate now) ++ hs ++
            [connHeader (keepAfter cx.http.keepaliveTimeout req st c)])
          (keepAfter cx.http.keepaliveTimeout req st c) := by
        intro c
        exact ⟨⟨now, by simp [baseHeaders]⟩, ⟨serverName cx.http.serverTokens, by simp [baseHeaders]⟩,
          by simp, keepAfter_canKeep⟩
      split
      · refine Sat.bind (sat_sendB ch sc sni _) (fun _ es4 h4 => ?_) (fun e es4 h4 => ?_)
        · subst h4
          refine Sat.pure ⟨sends_one ch _, ?_⟩
          have := answered_head (minor := req.minor) (code := st) (b := []) (hh true)
            (keepOK := KeepOK (.ok { status := st, sent := 0, keep := keepAfter cx.http.keepaliveTimeout req st true }))
            (fun o ho hk => by cases ho; exact hk) (sends_nil ch)
          simpa using this
        · subst h4
          refine ⟨sends_one ch _, ?_⟩
          have := answered_head (minor := req.minor) (code := st) (b := []) (hh true)
            (keepOK := KeepOK (.error e)) (fun o ho hk => by cases ho) (sends_nil ch)
          simpa using this
      · rename_i off len
        -- the ranged path: the head, then the file's pieces
        have hranged : Sat (do
              sendB (mLink ch sc sni) (renderHead st (baseHeaders cx.http.serverTokens (httpDate now) ++ hs ++
                [connHeader (keepAfter cx.http.keepaliveTimeout req st true)]))
              let n ← sendFileRange (mops S) (mLink ch sc sni) pathS off len
              Pure.pure ({ status := st, sent := n, keep := keepAfter cx.http.keepaliveTimeout req st (n == len) } : Out))
            (fun r es => Sends ch es ∧
              Answered ch req.minor (cx.http.keepaliveTimeout != 0 && req.keepAlive) (KeepOK r) es) := by
          refine Sat.bind (sat_sendB ch sc sni _) (fun _ es4 h4 => ?_) (fun e es4 h4 => ?_)
          · subst h4
            refine Sat.bind (sat_sendFileRange S ch sc sni pathS off len) (fun n es5 h5 => ?_)
              (fun e es5 h5 => ?_)
            · refine Sat.pure ⟨by simpa using sends_append.mpr ⟨sends_one ch _, h5⟩, ?_⟩
              have := answered_head (minor := req.minor) (code := st) (b := []) (hh true)
                (keepOK := KeepOK (.ok { status := st, sent := n, keep := keepAfter cx.http.keepaliveTimeout req st (n == len) }))
                (fun o ho hk => by cases ho; exact keepAfter_mono hk (fun _ => rfl)) h5
              simpa using this
            · refine ⟨by simpa using sends_append.mpr ⟨sends_one ch _, h5⟩, ?_⟩
              have := answered_head (minor := req.minor) (code := st) (b := []) (hh true)
                (keepOK := KeepOK (.error e)) (fun o ho hk => by cases ho) h5
              simpa using this
          · subst h4
            refine ⟨sends_one ch _, ?_⟩
            have := answered_head (minor := req.minor) (code := st) (b := []) (hh true)
              (keepOK := KeepOK (.error e)) (fun o ho hk => by cases ho) (sends_nil ch)
            simpa using this
        split
        · refine Sat.bind (sat_readWhole S pathS size mtime) (fun data es3 h3 => ?_)
            (fun e es3 h3 => by
              subst h3
              exact ⟨sends_nil ch, sends_noIn (sends_nil ch), [], interims_nil _, .inl ⟨rfl, fun o ho => by cases ho⟩⟩)
          subst h3
          split
          · refine Sat.bind (sat_send ch sc sni _) (fun _ es4 h4 => ?_) (fun e es4 h4 => ?_)
            · subst h4
              refine Sat.pure ⟨by simpa using sends_one ch _, ?_⟩
              have := answered_head (minor := req.minor) (code := st) (b := data.data.toList) (hh true)
                (keepOK := KeepOK (.ok { status := st, sent := size, keep := keepAfter cx.http.keepaliveTimeout req st true }))
                (fun o ho hk => by cases ho; exact hk) (sends_nil ch)
              rw [bytesOf_append_ba]; exact this
            · subst h4
              refine ⟨by simpa using sends_one ch _, ?_⟩
              have := answered_head (minor := req.minor) (code := st) (b := data.data.toList) (hh true)
                (keepOK := KeepOK (.error e)) (fun o ho hk => by cases ho) (sends_nil ch)
              rw [bytesOf_append_ba]; exact this
          · exact Sat.mono hranged (fun r es h => by simpa using h)
        · exact hranged

/-- A file answer: one head that is `HeadOk`, then the file's bytes; the connection stays open
only if that head said so. -/
theorem sat_sendFile (ch : Chan) (sc : Bytes) (sni : Option Bytes) (cx : Shell.Ctx) (req : Request)
    (path : Bytes) (size : Nat) (mtime : Int) (eff : Settings) (err : Option (Nat × List (Bytes × Bytes))) :
    Sat (sendFile (mops S) cx (mLink ch sc sni) req path size mtime eff err)
      (fun r es => Sends ch es ∧
        Answered ch req.minor (cx.http.keepaliveTimeout != 0 && req.keepAlive) (KeepOK r) es) := by
  unfold sendFile
  exact sat_sendFileAs S ch sc sni cx req req path size mtime eff err _
    (sat_sendFileAs S ch sc sni cx req (noRange req) path size mtime eff err _
      (Sat.mono (sat_sendErrorPage_ch S ch sc sni cx _ 500 req.minor _) (fun r es h => ⟨h.1, h.2.1⟩)))

end LeanNginx.Spec
