import LeanNginx.SpecRfc3
import LeanNginx.TlsLink
import LeanTLS.Spec.IOModel
/-!
# What the TLS link puts on the wire (RFC 9112 §9.7, §9.8; RFC 9846 §5.1, §5.5, §4.7.3, §6.1)

An `ssl` connection runs over `tlsLinkOf` (`TlsLink.lean`): `Conn.write`, `Conn.read`,
`Conn.close` of LeanTLS (RFC 9846), which are the engine programs `writeOp`, `readOp`, `closeOp`
run by `Prog.interp` (LeanTLS T28). LeanTLS's model `LeanTLS.Model.run` is that same interpreter
with pure effects (`run_eq_interp`): a world holds the input stream, everything sent (`out`), the
random tape, the clock and the connection state. Everything here is about `run`, over every world.

* `WRec`, `wireOf`: a protected record (secret, sequence number, type, content) and its bytes,
  `sealRecord` under the secret's traffic keys; `WRec.opens`: every such record opens to its
  content and type (LeanTLS's record round-trip). `appData`: the contents of the type-23 records,
  in order.
* `chunks_spec`: a write's pieces concatenate to the data, 1 to 2^14 bytes each.
* `writeOp_wire`: what a successful `Conn.write` sends: records whose application data is exactly
  the data — before a KeyUpdate it sends one KeyUpdate record under the old key and then the data
  under the next traffic secret from sequence number 0 (RFC 9846 §5.5, LeanTLS T96, T97);
  `writeOp_ok`: below the limits it succeeds. `closeOp_wire`: `Conn.close` sends close_notify
  under the current key. `readOp_okPres`: a successful read sends no application data (at most a
  KeyUpdate answering the peer).
* `TlsContract`, `tlsContract`: these, together, as one statement (formerly trusted, now proved).
* `linkProg`: what the link does for a connection's events; `tls_wire` (R73): over the model, the
  bytes on the wire after a TLS connection's events are records whose application data is
  exactly the HTTP bytes the connection sent (`txData .tls es`), with KeyUpdates as the only other
  records, ending with close_notify.

Trusted, not modelled (as in LeanTLS's `Spec/IOModel.lean`): that the socket's `send` delivers
the bytes in order and `IO.Ref` holds the state (the shells' effects `transportEffects`), and that
`Async` sequencing runs `Conn.close` to completion before the socket's shutdown.
-/

namespace LeanNginx.Spec
open LeanTLS LeanTLS.TLS13 LeanTLS.Record LeanTLS.Eng LeanTLS.Model

/-! ## Records on the wire -/

/-- A protected TLS record (RFC 9846 §5.2): the traffic secret whose keys seal it, its sequence
number, its content type and its content (the plaintext). -/
structure WRec where
  sec : ByteArray
  seq : Nat
  ty : UInt8
  c : ByteArray

/-- The record's bytes on the wire: `sealRecord` under the traffic keys of its secret (AEAD key
length `kl`) and its sequence number. -/
def WRec.bytes (kl : Nat) (r : WRec) : ByteArray :=
  sealRecord (trafficKeys r.sec kl).key (trafficKeys r.sec kl).iv r.seq r.ty r.c

/-- The bytes of records `rs`, one after the other. -/
def wireOf (kl : Nat) (rs : List WRec) : ByteArray := flat (rs.map (WRec.bytes kl))

theorem wireOf_append (kl : Nat) (a b : List WRec) :
    wireOf kl (a ++ b) = wireOf kl a ++ wireOf kl b := by
  simp only [wireOf, List.map_append, flat_append]

/-- The records of `sealedRun sec kl n ms`: the messages `ms` under `sec`, numbered from `n`. -/
def runRecs (sec : ByteArray) : Nat → List (UInt8 × ByteArray) → List WRec
  | _, [] => []
  | n, (ty, c) :: ms => ⟨sec, n, ty, c⟩ :: runRecs sec (n + 1) ms

theorem sealedRun_eq_wireOf (sec : ByteArray) (kl : Nat) :
    ∀ (n : Nat) (ms : List (UInt8 × ByteArray)), sealedRun sec kl n ms = wireOf kl (runRecs sec n ms)
  | _, [] => rfl
  | n, (ty, c) :: ms => by
    simp only [sealedRun, runRecs, wireOf, List.map_cons, flat, WRec.bytes]
    rw [sealedRun_eq_wireOf sec kl (n + 1) ms]
    rfl

/-- The application data records carry: the contents of the records of type 23, in order. -/
def appData : List WRec → List UInt8
  | [] => []
  | r :: rs => (if r.ty = 23 then r.c.data.toList else []) ++ appData rs

theorem appData_append : ∀ a b : List WRec, appData (a ++ b) = appData a ++ appData b
  | [], b => rfl
  | r :: a, b => by simp only [List.cons_append, appData, appData_append a b, List.append_assoc]

theorem appData_runRecs (sec : ByteArray) : ∀ (n : Nat) (cs : List ByteArray),
    appData (runRecs sec n (cs.map ((23 : UInt8), ·))) = cs.flatMap (·.data.toList)
  | _, [] => rfl
  | n, c :: cs => by
    simp only [List.map_cons, runRecs, appData, ↓reduceIte, appData_runRecs sec (n + 1) cs,
      List.flatMap_cons]

theorem runRecs_ty (sec : ByteArray) (ty : UInt8) : ∀ (n : Nat) (cs : List ByteArray),
    ∀ r ∈ runRecs sec n (cs.map (ty, ·)), r.ty = ty
  | _, [], r, hr => by simp [runRecs] at hr
  | n, c :: cs, r, hr => by
    simp only [List.map_cons, runRecs, List.mem_cons] at hr
    rcases hr with rfl | hr
    · rfl
    · exact runRecs_ty sec ty (n + 1) cs r hr

/-- The KeyUpdate message LeanTLS sends on its own (`update_not_requested`, RFC 9846 §4.7.3). -/
def kuMsg : ByteArray := hsMsg 24 (u8 0)

/-- A record carrying that KeyUpdate. -/
def IsKU (r : WRec) : Prop := r.ty = 22 ∧ r.c = kuMsg

/-- The `close_notify` alert record (RFC 9846 §6.1: level warning, description 0). -/
def IsCloseNotify (r : WRec) : Prop := r.ty = 21 ∧ r.c = alertBody 0

/-- **Every record on the wire decrypts to its content and type** (LeanTLS's record round-trip,
`Record.openRecord_sealRecord`): split into its 5-byte header and body and opened with its
secret's key and IV and its sequence number. -/
theorem WRec.opens (kl : Nat) (r : WRec) (h : r.ty ≠ 0) :
    openRecord (trafficKeys r.sec kl).key (trafficKeys r.sec kl).iv r.seq
      ((r.bytes kl).extract 0 5) ((r.bytes kl).extract 5 (r.bytes kl).size) = some (r.c, r.ty) :=
  openRecord_sealRecord _ _ _ _ h _

/-! ## The pieces of a write (RFC 9846 §5.1) -/

/-- The pieces `Dir.sealAll` cuts `data` into, from offset `off` in at most `fuel` steps: at most
2^14 bytes each, in order. -/
def pieces (data : ByteArray) : Nat → Nat → List ByteArray
  | 0, _ => []
  | fuel + 1, off =>
    data.extract off (off + min 16384 (data.size - off)) ::
      (if data.size ≤ off + min 16384 (data.size - off) then []
       else pieces data fuel (off + min 16384 (data.size - off)))

/-- The pieces of a write of `data`. -/
def chunks (data : ByteArray) : List ByteArray := pieces data (data.size / 16384 + 1) 0

theorem extract_toList (d : ByteArray) (a b : Nat) :
    (d.extract a b).data.toList = (d.data.toList.drop a).take (b - a) := by
  simp [ByteArray.data_extract, Array.toList_extract]

theorem pieces_spec (data : ByteArray) : ∀ (fuel off : Nat), data.size - off < fuel * 16384 →
    off < data.size →
    (pieces data fuel off).flatMap (·.data.toList) = data.data.toList.drop off ∧
    (∀ c ∈ pieces data fuel off, 0 < c.size ∧ c.size ≤ 16384) ∧
    (pieces data fuel off).length = (data.size - off - 1) / 16384 + 1
  | 0, off, h1, _ => by omega
  | fuel + 1, off, h1, h2 => by
    have hl : data.data.toList.length = data.size := Array.length_toList
    by_cases hend : data.size ≤ off + min 16384 (data.size - off)
    · have hp : pieces data (fuel + 1) off = [data.extract off (off + min 16384 (data.size - off))] := by
        simp only [pieces, hend, ↓reduceIte]
      rw [hp]
      refine ⟨?_, ?_, ?_⟩
      · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, extract_toList]
        apply List.take_of_length_le
        simp only [List.length_drop, hl]
        omega
      · intro c hc
        simp only [List.mem_singleton] at hc
        subst hc
        simp only [ByteArray.size_extract]
        omega
      · simp only [List.length_singleton]
        omega
    · have hm : min 16384 (data.size - off) = 16384 := by omega
      have hp : pieces data (fuel + 1) off =
          data.extract off (off + 16384) :: pieces data fuel (off + 16384) := by
        simp only [pieces, hm, show ¬ data.size ≤ off + 16384 by omega, ↓reduceIte]
      obtain ⟨i1, i2, i3⟩ := pieces_spec data fuel (off + 16384) (by omega) (by omega)
      rw [hp]
      refine ⟨?_, ?_, ?_⟩
      · rw [List.flatMap_cons, i1, extract_toList, show off + 16384 - off = 16384 by omega,
          ← List.drop_drop]
        exact List.take_append_drop _ _
      · intro c hc
        simp only [List.mem_cons] at hc
        rcases hc with rfl | hc
        · simp only [ByteArray.size_extract]; omega
        · exact i2 c hc
      · simp only [List.length_cons, i3]
        omega

/-- **The pieces of a write make up the data** (RFC 9846 §5.1): concatenated they are the data,
each has 1 to 2^14 bytes, and there are ⌈size / 2^14⌉ of them. -/
theorem chunks_spec (data : ByteArray) (h : 0 < data.size) :
    (chunks data).flatMap (·.data.toList) = data.data.toList ∧
    (∀ c ∈ chunks data, 0 < c.size ∧ c.size ≤ 16384) ∧
    (chunks data).length = (data.size - 1) / 16384 + 1 := by
  obtain ⟨h1, h2, h3⟩ := pieces_spec data (data.size / 16384 + 1) 0 (by omega) h
  unfold chunks
  exact ⟨by simpa using h1, h2, by simpa using h3⟩

theorem seal_dirAt_eq (sec : ByteArray) (kl n : Nat) (ty : UInt8) (c : ByteArray) :
    (dirAt sec kl n).seal ty c = if n < keyRecordLimit then
      some (sealRecord (trafficKeys sec kl).key (trafficKeys sec kl).iv n ty c, dirAt sec kl (n + 1))
    else none := rfl

theorem go_eq (ty : UInt8) (data sec : ByteArray) (kl : Nat) : ∀ (fuel off n : Nat) (acc : ByteArray),
    data.size - off < fuel * 16384 → off < data.size →
    Dir.sealAll.go ty data fuel off (dirAt sec kl n) acc =
      if n + (pieces data fuel off).length ≤ keyRecordLimit then
        some (acc ++ sealedRun sec kl n ((pieces data fuel off).map (ty, ·)),
          dirAt sec kl (n + (pieces data fuel off).length))
      else none
  | 0, off, n, acc, h1, _ => by omega
  | fuel + 1, off, n, acc, h1, h2 => by
    by_cases hend : data.size ≤ off + min 16384 (data.size - off)
    · have hp : pieces data (fuel + 1) off = [data.extract off (off + min 16384 (data.size - off))] := by
        simp only [pieces, hend, ↓reduceIte]
      rw [hp]
      simp only [Dir.sealAll.go, seal_dirAt_eq]
      by_cases hn : n < keyRecordLimit
      · simp only [hn, ↓reduceIte, ge_iff_le, hend, List.map_cons, List.map_nil, List.length_singleton,
          show n + 1 ≤ keyRecordLimit by omega, sealedRun, ByteArray.append_empty]
      · simp only [hn, ↓reduceIte, List.length_singleton, show ¬ n + 1 ≤ keyRecordLimit by omega]
    · have hm : min 16384 (data.size - off) = 16384 := by omega
      have hp : pieces data (fuel + 1) off =
          data.extract off (off + 16384) :: pieces data fuel (off + 16384) := by
        simp only [pieces, hm, show ¬ data.size ≤ off + 16384 by omega, ↓reduceIte]
      have ih := go_eq ty data sec kl fuel (off + 16384) (n + 1)
        (acc ++ sealRecord (trafficKeys sec kl).key (trafficKeys sec kl).iv n ty (data.extract off (off + 16384)))
        (by omega) (by omega)
      rw [hp]
      simp only [Dir.sealAll.go, seal_dirAt_eq, hm]
      by_cases hn : n < keyRecordLimit
      · simp only [hn, ↓reduceIte, ge_iff_le, show ¬ data.size ≤ off + 16384 by omega, ih,
          List.length_cons, List.map_cons, sealedRun, ByteArray.append_assoc,
          show n + 1 + (pieces data fuel (off + 16384)).length = n + ((pieces data fuel (off + 16384)).length + 1) by omega]
      · simp only [hn, ↓reduceIte, List.length_cons, show ¬ n + ((pieces data fuel (off + 16384)).length + 1) ≤ keyRecordLimit by omega]

/-- **`Dir.sendStep` on a write**: under `dirAt sec kl n` it seals exactly the pieces of the data
as records of type `ty` numbered `n, n+1, …`, or refuses (nothing sealed) when the last of them
would pass the key's record limit (RFC 9846 §5.5). -/
theorem sendStep_eq (ty : UInt8) (data sec : ByteArray) (kl n : Nat) (h : 0 < data.size) :
    Dir.sendStep ty data (dirAt sec kl n) =
      if n + (chunks data).length ≤ keyRecordLimit then
        (some (sealedRun sec kl n ((chunks data).map (ty, ·))), dirAt sec kl (n + (chunks data).length))
      else (none, dirAt sec kl n) := by
  unfold Dir.sendStep Dir.sealAll
  rw [go_eq ty data sec kl _ 0 n _ (by omega) h]
  unfold chunks
  by_cases hc : n + (pieces data (data.size / 16384 + 1) 0).length ≤ keyRecordLimit
  · simp only [hc, ↓reduceIte, ByteArray.empty_append]
  · simp only [hc, ↓reduceIte]

/-! ## The engine's operations over the model -/

theorem bind_ok_inv {α β : Type} {x : Prog α} {f : α → Prog β} {w w' : World} {b : β}
    (h : run (x >>= f) w = (.ok b, w')) : ∃ a w1, run x w = (.ok a, w1) ∧ run (f a) w1 = (.ok b, w') := by
  rw [run_bind] at h
  rcases hx : run x w with ⟨r, w1⟩
  rw [hx] at h
  cases r with
  | error e => simp at h
  | ok a => exact ⟨a, w1, rfl, h⟩

theorem failConn_not_ok {α : Type} (a : Option Nat) (m : String) (w w' : World) (x : α) :
    run (failConn a m : Prog α) w ≠ (.ok x, w') := by
  rw [failConn_run]; simp

/-- `sendSealed` on a connection that has not failed and sends under `dirAt sec kl n`: the pieces
of the data as consecutive records, or failure when the key's record limit would be passed. -/
theorem sendSealed_eq (ty : UInt8) (data sec : ByteArray) (kl n : Nat) (w : World)
    (hf : w.st.failed = false) (hwr : w.st.wr = some (dirAt sec kl n)) (hd : 0 < data.size) :
    run (sendSealed ty data) w =
      if n + (chunks data).length ≤ keyRecordLimit then
        (.ok (), { w with out := w.out ++ [sealedRun sec kl n ((chunks data).map (ty, ·))],
                          st := { w.st with wr := some (dirAt sec kl (n + (chunks data).length)) } })
      else run (failConn none "TLS: sequence numbers exhausted" : Prog Unit) w := by
  rw [sendSealed_run ty data _ w hf hwr, sendStep_eq ty data sec kl n hd]
  by_cases hc : n + (chunks data).length ≤ keyRecordLimit
  · simp only [hc, ↓reduceIte]
  · simp only [hc, ↓reduceIte]

theorem kuMsg_size : kuMsg.size = 5 := by
  simp [kuMsg, hsMsg, ByteArray.size_append]

theorem chunks_kuMsg : (chunks kuMsg).length = 1 := by
  rw [(chunks_spec kuMsg (by rw [kuMsg_size]; omega)).2.2, kuMsg_size]

/-- **A KeyUpdate LeanTLS sends on its own** (`keyUpdateOp false`, the automatic one of
`Conn.write` and the answer to a peer's request): if it succeeds, the key had a record to spare
and the epoch limit was not reached, it sent exactly one record, the KeyUpdate under the current
key and sequence number, and the connection now sends under the next traffic secret from
sequence number 0 (RFC 9846 §4.7.3, §5.5; LeanTLS T97). -/
theorem keyUpdateOp_ok (sec : ByteArray) (kl n : Nat) (w w' : World) (hf : w.st.failed = false)
    (hwr : w.st.wr = some (dirAt sec kl n)) (h : run (keyUpdateOp false) w = (.ok (), w')) :
    n < keyRecordLimit ∧ w.st.kuSent < maxKeyUpdates ∧
    w'.out = w.out ++ [sealedRun sec kl n [(22, kuMsg)]] ∧
    w'.st.wr = some (dirAt (nextTrafficSecret sec) kl 0) ∧ w'.st.failed = w.st.failed ∧
    w'.st.kuSent = w.st.kuSent + 1 := by
  by_cases hk : maxKeyUpdates ≤ w.st.kuSent
  · simp [keyUpdateOp, run_getSt_bind, hk] at h
  have hk' : w.st.kuSent < maxKeyUpdates := by omega
  by_cases hn : n < keyRecordLimit
  · rw [keyUpdateOp_sends false sec kl n w hf hwr hn hk'] at h
    simp only [Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    refine ⟨hn, hk', ?_, rfl, rfl, rfl⟩
    simp [kuMsg]
  · exfalso
    simp only [keyUpdateOp, run_getSt_bind, hk, ↓reduceIte] at h
    obtain ⟨_, w1, h1, -⟩ := bind_ok_inv h
    have hm : 0 < (hsMsg 24 (u8 (if (false && !w.st.kuRequested) = true then 1 else 0))).size := by
      simp [hsMsg, ByteArray.size_append]
    rw [sendSealed_eq 22 _ sec kl n w hf hwr hm] at h1
    have hc : (chunks (hsMsg 24 (u8 (if (false && !w.st.kuRequested) = true then 1 else 0)))).length = 1 := by
      simpa [kuMsg] using chunks_kuMsg
    simp only [hc, show ¬ n + 1 ≤ keyRecordLimit by omega, ↓reduceIte] at h1
    exact failConn_not_ok _ _ _ _ _ h1

/-- `Conn.write` (`writeOp`) of non-empty data on a connection that has not failed: a KeyUpdate
first exactly when the write would bring the key to its usage limit and the epoch limit allows
(RFC 9846 §5.5), then the data. -/
theorem writeOp_eq (data sec : ByteArray) (kl n : Nat) (w : World)
    (hf : w.st.failed = false) (hwr : w.st.wr = some (dirAt sec kl n)) (hd : 0 < data.size) :
    run (writeOp data) w =
      if (needsKeyUpdate (dirAt sec kl n) data.size && decide (w.st.kuSent < maxKeyUpdates)) = true then
        run (keyUpdateOp false >>= fun _ => sendSealed 23 data) w
      else run (sendSealed 23 data) w := by
  unfold writeOp
  by_cases hc : (needsKeyUpdate (dirAt sec kl n) data.size && decide (w.st.kuSent < maxKeyUpdates)) = true
  · simp only [show data.size ≠ 0 by omega, ↓reduceIte, run_getSt_bind, hwr, hf, Bool.not_false,
      Bool.true_and, hc]
  · simp only [Bool.not_eq_true] at hc
    simp only [show data.size ≠ 0 by omega, ↓reduceIte, run_getSt_bind, hwr, hf, Bool.not_false,
      Bool.true_and, hc, Bool.false_eq_true]

theorem flat_snoc2 (l : List ByteArray) (a b : ByteArray) : flat (l ++ [a, b]) = flat l ++ a ++ b := by
  rw [show l ++ [a, b] = (l ++ [a]) ++ [b] by simp, flat_snoc, flat_snoc]

/-- **What `Conn.write` puts on the wire** (RFC 9112 §9.7; RFC 9846 §5.1, §5.5, §4.7.3), when it
succeeds on a connection that has not failed: records whose type-23 contents are exactly the
data, in order — the pieces of the data under one key, preceded by a KeyUpdate under the previous
key when the write needed a key update — and nothing else; the connection has not failed and
sends under some secret's keys. If every write is below 2^37 bytes, the key it ends with has a
record to spare (for close_notify), unless the epoch limit of KeyUpdates is reached. -/
theorem writeOp_wire (data sec : ByteArray) (kl n : Nat) (w w' : World)
    (hf : w.st.failed = false) (hwr : w.st.wr = some (dirAt sec kl n)) (hd : 0 < data.size)
    (h : run (writeOp data) w = (.ok (), w')) :
    w'.st.failed = false ∧ ∃ (rs : List WRec) (sec' : ByteArray) (n' : Nat),
      flat w'.out = flat w.out ++ wireOf kl rs ∧ w'.st.wr = some (dirAt sec' kl n') ∧
      appData rs = data.data.toList ∧ (∀ r ∈ rs, r.ty = 23 ∨ IsKU r) ∧
      (data.size < 2 ^ 37 → n' < keyRecordLimit ∨ maxKeyUpdates ≤ w'.st.kuSent) := by
  obtain ⟨hc1, -, hc3⟩ := chunks_spec data hd
  have hlim : keyRecordLimit = 16777216 := rfl
  have hmax : maxPlaintextLen = 16384 := rfl
  rw [writeOp_eq data sec kl n w hf hwr hd] at h
  by_cases hc : (needsKeyUpdate (dirAt sec kl n) data.size && decide (w.st.kuSent < maxKeyUpdates)) = true
  · simp only [hc, ↓reduceIte] at h
    obtain ⟨_, w1, h1, h2⟩ := bind_ok_inv h
    obtain ⟨hn, hku, ho1, hwr1, hf1, hk1⟩ := keyUpdateOp_ok sec kl n w w1 hf hwr h1
    rw [sendSealed_eq 23 data _ kl 0 w1 (by rw [hf1, hf]) hwr1 hd] at h2
    by_cases hc2 : 0 + (chunks data).length ≤ keyRecordLimit
    · simp only [hc2, ↓reduceIte, Prod.mk.injEq] at h2
      obtain ⟨-, rfl⟩ := h2
      refine ⟨by simp [hf1, hf], [⟨sec, n, 22, kuMsg⟩] ++
        runRecs (nextTrafficSecret sec) 0 ((chunks data).map ((23 : UInt8), ·)), nextTrafficSecret sec,
        0 + (chunks data).length, ?_, rfl, ?_, ?_, ?_⟩
      · simp only [flat_snoc, ho1, wireOf_append, ← sealedRun_eq_wireOf]
        simp [sealedRun, wireOf, flat, WRec.bytes, ByteArray.append_assoc]
      · rw [appData_append, appData_runRecs, hc1]
        simp [appData]
      · intro r hr
        rcases List.mem_append.mp hr with hr | hr
        · simp only [List.mem_singleton] at hr
          subst hr
          exact .inr ⟨rfl, rfl⟩
        · exact .inl (runRecs_ty _ _ _ _ r hr)
      · intro hs
        left
        rw [hc3, hlim]
        omega
    · simp only [hc2, ↓reduceIte] at h2
      exact absurd h2 (failConn_not_ok _ _ _ _ _)
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
    rw [sendSealed_eq 23 data sec kl n w hf hwr hd] at h
    by_cases hc2 : n + (chunks data).length ≤ keyRecordLimit
    · simp only [hc2, ↓reduceIte, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      refine ⟨hf, runRecs sec n ((chunks data).map ((23 : UInt8), ·)), sec, n + (chunks data).length,
        ?_, rfl, ?_, fun r hr => .inl (runRecs_ty _ _ _ _ r hr), ?_⟩
      · simp only [flat_snoc, sealedRun_eq_wireOf]
      · rw [appData_runRecs, hc1]
      · intro hs
        by_cases hk : w.st.kuSent < maxKeyUpdates
        · left
          have hneed : needsKeyUpdate (dirAt sec kl n) data.size = false := by
            simpa [hk] using hc
          simp only [needsKeyUpdate, recordsFor, dirAt, decide_eq_false_iff_not, hmax] at hneed
          rw [hc3]
          omega
        · right
          simp only
          omega
    · simp only [hc2, ↓reduceIte] at h
      exact absurd h (failConn_not_ok _ _ _ _ _)

/-- **What `Conn.close` puts on the wire** (`closeOp`, RFC 9846 §6.1), on a connection that has not
failed: the close_notify alert as one record under the current key and sequence number, when the
key has a record to spare; otherwise nothing (the connection is marked failed). It never fails and
changes no KeyUpdate count. -/
theorem closeOp_wire (sec : ByteArray) (kl n : Nat) (w w' : World) (hf : w.st.failed = false)
    (hwr : w.st.wr = some (dirAt sec kl n)) (h : run closeOp w = (.ok (), w')) :
    w'.st.kuSent = w.st.kuSent ∧
    ((n < keyRecordLimit ∧ w'.out = w.out ++ [sealedRun sec kl n [(21, alertBody 0)]]) ∨
     (keyRecordLimit ≤ n ∧ w'.out = w.out)) := by
  by_cases hn : n < keyRecordLimit
  · rw [closeOp_sends sec kl n w hf hwr hn] at h
    simp only [Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact ⟨rfl, .inl ⟨hn, rfl⟩⟩
  · have hc : (chunks (alertBody 0)).length = 1 := by
      rw [(chunks_spec (alertBody 0) (by rw [alertBody_size]; omega)).2.2, alertBody_size]
    simp only [closeOp, run_getSt_bind, hf, hwr, Bool.false_eq_true, ↓reduceIte,
      sendStep_eq 21 (alertBody 0) sec kl n (by rw [alertBody_size]; omega), hc,
      show ¬ n + 1 ≤ keyRecordLimit by omega, run_setSt, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact ⟨rfl, .inr ⟨by omega, rfl⟩⟩

/-! ## Reads keep what was sent: application data only from writes -/

/-- `p` keeps `I` on every run that succeeds. -/
def OkPres (I : World → Prop) {α : Type} (p : Prog α) : Prop :=
  ∀ w a w', I w → run p w = (.ok a, w') → I w'

theorem OkPres.bind {I : World → Prop} {α β : Type} {x : Prog α} {f : α → Prog β}
    (hx : OkPres I x) (hf : ∀ a, OkPres I (f a)) : OkPres I (x >>= f) := by
  intro w b w' hw h
  obtain ⟨a, w1, h1, h2⟩ := bind_ok_inv h
  exact hf a w1 b w' (hx w a w1 hw h1) h2

theorem OkPres.pure {I : World → Prop} {α : Type} (a : α) : OkPres I (Pure.pure a : Prog α) := by
  intro w b w' hw h
  simp only [run_pure, Prod.mk.injEq] at h
  obtain ⟨-, rfl⟩ := h
  exact hw

theorem OkPres.failConn {I : World → Prop} {α : Type} (a : Option Nat) (m : String) :
    OkPres I (LeanTLS.failConn a m : Prog α) :=
  fun w _ w' _ h => absurd h (failConn_not_ok a m w w' _)

/-- What the read path needs of a property of worlds: it survives steps that send nothing and keep
the sending direction, the failure flag and the KeyUpdate count; it gives a sending direction
`dirAt sec kl n` on a connection that has not failed; and it survives one KeyUpdate record sent
under that direction followed by the switch to the next traffic secret. -/
structure ReadClosed (I : World → Prop) (kl : Nat) : Prop where
  frame : ∀ w w', I w → w'.out = w.out → w'.st.wr = w.st.wr → w'.st.failed = w.st.failed →
    w'.st.kuSent = w.st.kuSent → I w'
  dir : ∀ w, I w → w.st.failed = false ∧ ∃ sec n, w.st.wr = some (dirAt sec kl n)
  ku : ∀ w w' sec n, I w → w.st.wr = some (dirAt sec kl n) → n < keyRecordLimit →
    w'.out = w.out ++ [sealedRun sec kl n [(22, kuMsg)]] →
    w'.st.wr = some (dirAt (nextTrafficSecret sec) kl 0) → w'.st.failed = w.st.failed →
    w'.st.kuSent = w.st.kuSent + 1 → I w'

section
variable {I : World → Prop} {kl : Nat} (hI : ReadClosed I kl)
include hI

theorem keyUpdate_okPres : OkPres I (keyUpdateOp false) := by
  intro w a w' hw h
  obtain ⟨hf, sec, n, hwr⟩ := hI.dir w hw
  obtain ⟨hn, -, ho, hwr', hf', hk'⟩ := keyUpdateOp_ok sec kl n w w' hf hwr h
  exact hI.ku w w' sec n hw hwr hn ho hwr' hf' hk'

theorem onKeyUpdate_okPres (req : Bool) : OkPres I (onKeyUpdate req) := by
  intro w a w' hw h
  simp only [onKeyUpdate, run_modifySt_bind, run_getSt_bind] at h
  have h1 := hI.frame w { w with st := { w.st with rd := w.st.rd.next, kuRequested := false } } hw
    rfl rfl rfl rfl
  split at h
  · exact keyUpdate_okPres hI _ _ _ h1 h
  · exact OkPres.pure () _ _ _ h1 h

theorem handlePost_okPres (t : Bool) : ∀ n, OkPres I (handlePost t n)
  | 0 => OkPres.pure ()
  | n + 1 => by
    intro w a w' hw h
    simp only [handlePost, run_getSt_bind] at h
    split at h
    · exact OkPres.pure () _ _ _ hw h
    · simp only [run_setSt_bind] at h
      split at h
      · refine handlePost_okPres t n _ _ _ ?_ h
        exact hI.frame w _ hw rfl rfl rfl rfl
      · refine (OkPres.bind (onKeyUpdate_okPres hI _) (fun _ => handlePost_okPres t n)) _ _ _ ?_ h
        exact hI.frame w _ hw rfl rfl rfl rfl
      · refine OkPres.failConn _ _ _ _ _ ?_ h
        exact hI.frame w _ hw rfl rfl rfl rfl

theorem readLoop_okPres (t : Bool) (ms : Nat) (dl : Option Int) : ∀ n, OkPres I (readLoop t ms dl n)
  | 0 => OkPres.failConn _ _
  | n + 1 => by
    intro w a w' hw h
    simp only [readLoop, run_getSt_bind] at h
    split at h
    · simp at h
    split at h
    · exact OkPres.pure _ _ _ _ hw h
    obtain ⟨r, w1, hr, ho, rb, hs⟩ := readRecord_frame ms dl recvFuel w
    rw [run_bind_ok hr] at h
    simp only [run_getSt_bind] at h
    have h1 := hI.frame w w1 hw ho (by rw [hs]) (by rw [hs]) (by rw [hs])
    split at h
    · exact OkPres.pure _ _ _ _ h1 h
    · split at h
      · simp only [run_setSt_bind] at h
        split at h
        · refine readLoop_okPres t ms dl n _ _ _ ?_ h
          exact hI.frame w1 _ h1 rfl rfl rfl rfl
        · refine OkPres.pure _ _ _ _ ?_ h
          exact hI.frame w1 _ h1 rfl rfl rfl rfl
      · simp only [run_setSt_bind] at h
        refine (OkPres.bind (handlePost_okPres hI t _) (fun _ => readLoop_okPres t ms dl n)) _ _ _ ?_ h
        exact hI.frame w1 _ h1 rfl rfl rfl rfl
      · simp only [run_setSt_bind] at h
        refine OkPres.pure _ _ _ _ ?_ h
        exact hI.frame w1 _ h1 rfl rfl rfl rfl
      · exact OkPres.failConn _ _ _ _ _ h1 h

/-- **Reads send no application data** (`Conn.read`, `readOp`): on every successful read, the
property survives — whatever a read sends (a KeyUpdate answering the peer's request, RFC 9846
§4.7.3) is a KeyUpdate record. -/
theorem readOp_okPres (t : Bool) (ms : Nat) (total : Option Nat) : OkPres I (readOp t ms total) := by
  unfold readOp
  split
  · exact readLoop_okPres hI t ms none _
  · intro w a w' hw h
    simp only [run_clock_bind] at h
    refine readLoop_okPres hI t ms _ _ _ _ _ ?_ h
    exact hI.frame w _ hw rfl rfl rfl rfl

end


/-! ## Below the limits a write succeeds -/

/-- **`Conn.write` succeeds below the limits**: on a connection that has not failed, whose key has
a record to spare, below the epoch limit of KeyUpdates, a write of less than 2^37 bytes never
fails (it updates the key first when it must, RFC 9846 §5.5). -/
theorem writeOp_ok (data sec : ByteArray) (kl n : Nat) (w : World) (hf : w.st.failed = false)
    (hwr : w.st.wr = some (dirAt sec kl n)) (hn : n < keyRecordLimit)
    (hk : w.st.kuSent < maxKeyUpdates) (hs : data.size < 2 ^ 37) :
    (run (writeOp data) w).1 = .ok () := by
  by_cases h0 : data.size = 0
  · simp [writeOp, h0]
  have hd : 0 < data.size := by omega
  obtain ⟨-, -, hc3⟩ := chunks_spec data hd
  have hlim : keyRecordLimit = 16777216 := rfl
  have hmax : maxPlaintextLen = 16384 := rfl
  rw [writeOp_eq data sec kl n w hf hwr hd]
  by_cases hc : (needsKeyUpdate (dirAt sec kl n) data.size && decide (w.st.kuSent < maxKeyUpdates)) = true
  · simp only [hc, ↓reduceIte]
    rw [run_bind_ok (keyUpdateOp_sends false sec kl n w hf hwr hn hk)]
    rw [sendSealed_eq 23 data (nextTrafficSecret sec) kl 0 _ (by simp [hf]) rfl hd]
    rw [if_pos (by rw [hc3, hlim]; omega)]
  · simp only [hc, Bool.false_eq_true, ↓reduceIte]
    have hneed : needsKeyUpdate (dirAt sec kl n) data.size = false := by simpa [hk] using hc
    simp only [needsKeyUpdate, recordsFor, dirAt, decide_eq_false_iff_not, hmax] at hneed
    rw [sendSealed_eq 23 data sec kl n w hf hwr hd, if_pos (by rw [hc3]; omega)]

/-! ## Whole connections: the link's program for a connection's events -/

/-- What was sent after `pre`: protected records `rs` — application data and KeyUpdates only —
whose application data is `D`; the connection has not failed and sends under `dirAt sec kl n`;
with `room`, its key has a record to spare unless the epoch limit of KeyUpdates is reached. -/
def Wire (pre : ByteArray) (kl : Nat) (D : List UInt8) (room : Bool) (w : World) : Prop :=
  w.st.failed = false ∧ ∃ (rs : List WRec) (sec : ByteArray) (n : Nat),
    w.st.wr = some (dirAt sec kl n) ∧ flat w.out = pre ++ wireOf kl rs ∧ appData rs = D ∧
    (∀ r ∈ rs, r.ty = 23 ∨ IsKU r) ∧
    (room = true → n < keyRecordLimit ∨ maxKeyUpdates ≤ w.st.kuSent)

theorem wire_readClosed (pre : ByteArray) (kl : Nat) (D : List UInt8) (room : Bool) :
    ReadClosed (Wire pre kl D room) kl where
  frame := by
    rintro w w' ⟨hf, rs, sec, n, hwr, ho, hd, ht, hr⟩ h1 h2 h3 h4
    refine ⟨h3.trans hf, rs, sec, n, h2.trans hwr, by rw [h1]; exact ho, hd, ht, ?_⟩
    rw [h4]; exact hr
  dir := fun _ ⟨hf, _, sec, n, hwr, _⟩ => ⟨hf, sec, n, hwr⟩
  ku := by
    rintro w w' sec n ⟨hf, rs, -, -, -, ho, hd, ht, -⟩ - - hout hwr' hf' -
    refine ⟨hf'.trans hf, rs ++ [⟨sec, n, 22, kuMsg⟩], nextTrafficSecret sec, 0, hwr', ?_, ?_, ?_,
      fun _ => .inl (by decide)⟩
    · rw [hout, flat_snoc, ho, wireOf_append, ByteArray.append_assoc, sealedRun_eq_wireOf]
      rfl
    · rw [appData_append, hd]
      simp [appData]
    · intro r hr
      rcases List.mem_append.mp hr with hr | hr
      · exact ht r hr
      · simp only [List.mem_singleton] at hr
        subst hr
        exact .inr ⟨rfl, rfl⟩

theorem write_wire {pre : ByteArray} {kl : Nat} {D : List UInt8} {room : Bool} {w w' : World}
    (data : ByteArray) (hw : Wire pre kl D room w) (hs : room = true → data.size < 2 ^ 37)
    (h : run (writeOp data) w = (.ok (), w')) : Wire pre kl (D ++ data.data.toList) room w' := by
  obtain ⟨hf, rs, sec, n, hwr, ho, hd, ht, hr⟩ := hw
  by_cases h0 : data.size = 0
  · simp only [writeOp, h0, ↓reduceIte, run_pure, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    have hnil : data.data.toList = [] := by
      apply List.eq_nil_of_length_eq_zero
      rw [Array.length_toList]
      exact h0
    exact ⟨hf, rs, sec, n, hwr, ho, by rw [hnil, List.append_nil, hd], ht, hr⟩
  · obtain ⟨hf', rs', sec', n', ho', hwr', hd', ht', hr'⟩ :=
      writeOp_wire data sec kl n w w' hf hwr (by omega) h
    refine ⟨hf', rs ++ rs', sec', n', hwr', ?_, ?_, ?_, fun hroom => hr' (hs hroom)⟩
    · rw [ho', ho, wireOf_append, ByteArray.append_assoc]
    · rw [appData_append, hd, hd']
    · intro r hr
      rcases List.mem_append.mp hr with hr | hr
      · exact ht r hr
      · exact ht' r hr

/-- What the TLS link (`tlsLinkOf`) does for one event of a connection, as a LeanTLS engine
program: a send on the TLS channel is `Conn.write` (`writeOp`), a read on it is `Conn.read`
(`readOp false ms none`, with the read's wait `ms`), closing it is `Conn.close` (`closeOp`); events
of other channels (upstreams) do not touch this connection. -/
def linkOp (ms : Nat) : Model.Ev → Prog Unit
  | .send .tls b => writeOp b
  | .recv .tls _ => readOp false ms none >>= fun _ => Pure.pure ()
  | .close .tls => closeOp
  | _ => Pure.pure ()

/-- The link's program for a connection's events, in order; the `k`-th read waits `wait k`. -/
def linkProg (wait : Nat → Nat) : Nat → List Model.Ev → Prog Unit
  | _, [] => Pure.pure ()
  | k, e :: es => linkOp (wait k) e >>= fun _ => linkProg wait (k + 1) es

theorem tlsLinkOf_send (t : LeanTLS.Server.Conn) (sd : Std.Async.Async Unit)
    (lim : Nat → Std.Async.Async Unit) (b : ByteArray) :
    (tlsLinkOf t sd lim).send b = (writeOp b).interp t.effects := rfl

/-- `tlsLinkOf`'s close runs `Conn.close` (`closeOp`, which sends close_notify) to completion and
only then shuts the socket down. -/
theorem tlsLinkOf_close (t : LeanTLS.Server.Conn) (sd : Std.Async.Async Unit)
    (lim : Nat → Std.Async.Async Unit) :
    (tlsLinkOf t sd lim).close = (do closeOp.interp t.effects; sd) := rfl

theorem tlsLinkOf_recv (t : LeanTLS.Server.Conn) (sd : Std.Async.Async Unit)
    (lim : Nat → Std.Async.Async Unit) (ms : Nat) :
    (tlsLinkOf t sd lim).recv ms = t.read ms := rfl

theorem run_pure_inv {w w' : World} (h : run (Pure.pure () : Prog Unit) w = (.ok (), w')) : w' = w := by
  simp only [run_pure, Prod.mk.injEq] at h
  exact h.2.symm

theorem linkOp_wire {pre : ByteArray} {kl : Nat} {D : List UInt8} {room : Bool} {w w' : World}
    (ms : Nat) (e : Model.Ev) (hc : e ≠ .close .tls)
    (hs : room = true → ∀ b, e = .send .tls b → b.size < 2 ^ 37)
    (hw : Wire pre kl D room w) (h : run (linkOp ms e) w = (.ok (), w')) :
    Wire pre kl (D ++ txData .tls [e]) room w' := by
  rcases e with ⟨c, r⟩ | ⟨c, b⟩ | c | ⟨u, i⟩ | u
  · cases c with
    | tls =>
      have := (OkPres.bind (readOp_okPres (wire_readClosed pre kl D room) false ms none)
        (fun _ => OkPres.pure ())) w () w' hw h
      simpa [txData] using this
    | client => rw [run_pure_inv h]; simpa [txData] using hw
    | up i => rw [run_pure_inv h]; simpa [txData] using hw
  · cases c with
    | tls => simpa [txData] using write_wire b hw (fun hr => hs hr b rfl) h
    | client => rw [run_pure_inv h]; simpa [txData] using hw
    | up i => rw [run_pure_inv h]; simpa [txData] using hw
  · cases c with
    | tls => exact absurd rfl hc
    | client => rw [run_pure_inv h]; simpa [txData] using hw
    | up i => rw [run_pure_inv h]; simpa [txData] using hw
  · rw [run_pure_inv h]; simpa [txData] using hw
  · rw [run_pure_inv h]; simpa [txData] using hw

/-- The link's program for a connection's events followed by its close: what was sent is records
`rs` (application data and KeyUpdates) carrying the events' HTTP bytes, then `tail`: close_notify
under the key in use, or nothing when that key had no record to spare. -/
theorem linkProg_close (wait : Nat → Nat) (pre : ByteArray) (kl : Nat) (room : Bool) :
    ∀ (xs : List Model.Ev) (k : Nat) (D : List UInt8) (w w' : World),
    (∀ e ∈ xs, e ≠ .close .tls) → (room = true → ∀ b, Model.Ev.send .tls b ∈ xs → b.size < 2 ^ 37) →
    Wire pre kl D room w → run (linkProg wait k (xs ++ [.close .tls])) w = (.ok (), w') →
    ∃ (rs tail : List WRec), flat w'.out = pre ++ wireOf kl (rs ++ tail) ∧
      appData rs = D ++ txData .tls xs ∧ (∀ r ∈ rs, r.ty = 23 ∨ IsKU r) ∧
      (tail = [] ∨ ∃ s q, tail = [⟨s, q, 21, alertBody 0⟩]) ∧
      (room = true → w'.st.kuSent < maxKeyUpdates → tail ≠ [])
  | [], k, D, w, w', _, _, hw, h => by
    obtain ⟨hf, rs, sec, n, hwr, ho, hd, ht, hr⟩ := hw
    simp only [List.nil_append, linkProg, linkOp] at h
    obtain ⟨⟨⟩, w1, h1, h2⟩ := bind_ok_inv h
    have hw' : w' = w1 := run_pure_inv h2
    subst hw'
    obtain ⟨hk, hcase⟩ := closeOp_wire sec kl n w w' hf hwr h1
    rcases hcase with ⟨hn, hout⟩ | ⟨hn, hout⟩
    · refine ⟨rs, [⟨sec, n, 21, alertBody 0⟩], ?_, by simpa [txData] using hd, ht, .inr ⟨sec, n, rfl⟩,
        fun _ _ => by simp⟩
      rw [hout, flat_snoc, ho, wireOf_append, ByteArray.append_assoc, sealedRun_eq_wireOf]
      rfl
    · refine ⟨rs, [], by rw [hout, ho, List.append_nil], by simpa [txData] using hd, ht, .inl rfl, ?_⟩
      intro hroom hku
      rcases hr hroom with h' | h'
      · omega
      · rw [hk] at hku; omega
  | x :: xs, k, D, w, w', hc, hs, hw, h => by
    simp only [List.cons_append, linkProg] at h
    obtain ⟨_, w1, h1, h2⟩ := bind_ok_inv h
    have hw1 := linkOp_wire (wait k) x (hc x (by simp)) (fun hr b hb => hs hr b (by simp [hb])) hw h1
    obtain ⟨rs, tail, h3, h4, h5, h6, h7⟩ := linkProg_close wait pre kl room xs (k + 1) _ w1 w'
      (fun e he => hc e (by simp [he])) (fun hr b hb => hs hr b (by simp [hb])) hw1 h2
    refine ⟨rs, tail, h3, ?_, h5, h6, h7⟩
    rw [h4, List.append_assoc, ← txData_append]
    rfl

/-- **R73's theorem: the wire of a TLS connection** (RFC 9112 §9.7, §9.8; RFC 9846 §5, §6.1).
For every connection on an `ssl` port (a `ConnTrace` on the TLS channel, R43), every LeanTLS world
after the handshake (a connection that has not failed, sending under the traffic secret `sec` from
sequence number `n`) and every wait of its reads: if the link's program for the connection's
events (`linkProg`: `Conn.write`/`Conn.read`/`Conn.close` for its sends, reads and close) succeeds,
then what it sent is protected records, each of which opens to its content and type, such that

* the application data records (type 23) carry, in order and concatenated, exactly the bytes the
  connection's HTTP layer sent (`txData .tls es`) — before and after any KeyUpdate;
* every other record before the last is a KeyUpdate (LeanTLS's own, RFC 9846 §5.5, §4.7.3);
* the last record is close_notify, when every write was below 2^37 bytes, the key had a record to
  spare after the handshake, and the epoch limit of KeyUpdates (2^48 − 4) was not reached;
  otherwise there is no close_notify and nothing after the records above. -/
theorem tls_wire (cx : Shell.Ctx) (sc : Bytes) (sni : Option Bytes) (p : Bytes) (es : List Model.Ev)
    (hT : ConnTrace cx .tls sc sni p es) (wait : Nat → Nat) (kl : Nat) (sec : ByteArray) (n : Nat)
    (w w' : World) (hf : w.st.failed = false) (hwr : w.st.wr = some (dirAt sec kl n))
    (h : run (linkProg wait 0 es) w = (.ok (), w')) :
    ∃ (body tail : List WRec), flat w'.out = flat w.out ++ wireOf kl (body ++ tail) ∧
      (∀ r ∈ body ++ tail, openRecord (trafficKeys r.sec kl).key (trafficKeys r.sec kl).iv r.seq
        ((r.bytes kl).extract 0 5) ((r.bytes kl).extract 5 (r.bytes kl).size) = some (r.c, r.ty)) ∧
      appData body = txData .tls es ∧ (∀ r ∈ body, r.ty = 23 ∨ IsKU r) ∧
      (tail = [] ∨ ∃ s q, tail = [⟨s, q, 21, alertBody 0⟩]) ∧
      ((∀ b, Model.Ev.send .tls b ∈ es → b.size < 2 ^ 37) → n < keyRecordLimit →
        w'.st.kuSent < maxKeyUpdates → tail ≠ []) := by
  obtain ⟨es', L, rfl, hc, hL⟩ := connTrace_end hT
  have hnc : ∀ e ∈ es' ++ L, e ≠ .close .tls := by
    intro e he
    rcases List.mem_append.mp he with he | he
    · exact (hc e he).1
    · rcases hL with rfl | ⟨x, rfl, -⟩
      · simp at he
      · simp only [List.mem_singleton] at he
        subst he
        simp
  let room : Bool := (es' ++ L).all (fun e => match e with
    | .send .tls b => decide (b.size < 2 ^ 37)
    | _ => true) && decide (n < keyRecordLimit)
  have hroom : room = true → ∀ b, Model.Ev.send .tls b ∈ es' ++ L → b.size < 2 ^ 37 := by
    intro hr b hb
    simp only [room, Bool.and_eq_true, List.all_eq_true] at hr
    simpa using hr.1 _ hb
  have hw0 : Wire (flat w.out) kl [] room w := by
    refine ⟨hf, [], sec, n, hwr, by simp [wireOf, flat], rfl, by simp, fun hr => .inl ?_⟩
    simp only [room, Bool.and_eq_true, decide_eq_true_eq] at hr
    exact hr.2
  obtain ⟨rs, tail, h1, h2, h3, h4, h5⟩ :=
    linkProg_close wait (flat w.out) kl room (es' ++ L) 0 [] w w' hnc hroom hw0 h
  have hty : ∀ r ∈ rs ++ tail, r.ty ≠ 0 := by
    intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · rcases h3 r hr with h | h
      · rw [h]; decide
      · rw [h.1]; decide
    · rcases h4 with rfl | ⟨s, q, rfl⟩
      · simp at hr
      · simp only [List.mem_singleton] at hr
        subst hr
        exact (by decide : (21 : UInt8) ≠ 0)
  refine ⟨rs, tail, h1, fun r hr => WRec.opens kl r (hty r hr), ?_, h3, h4, ?_⟩
  · rw [h2, List.nil_append, txData_append Model.Chan.tls (es' ++ L) [.close .tls]]
    simp [txData]
  · intro hs hn hk
    apply h5 _ hk
    simp only [room, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
    refine ⟨fun e he => ?_, hn⟩
    rcases e with ⟨c, r⟩ | ⟨c, b⟩ | c | ⟨u, i⟩ | u
    · rfl
    · cases c with
      | tls => simpa using hs b (List.mem_append_left _ he)
      | client => rfl
      | up i => rfl
    · cases c <;> rfl
    · rfl
    · rfl

/-! ## The contract with LeanTLS, proved -/

/-- **What leannginx needs from LeanTLS** (formerly trusted): the link's operations are LeanTLS's
engine programs run by the interpreter the model is; a successful `Conn.write` sends records whose
application data is exactly the data (with at most a KeyUpdate before it, RFC 9846 §5.5), and
below the limits it succeeds; `Conn.close` sends close_notify under the current key; a successful
`Conn.read` sends no application data. -/
def TlsContract : Prop :=
  (∀ (t : LeanTLS.Server.Conn) (sd : Std.Async.Async Unit) (lim : Nat → Std.Async.Async Unit) (b : ByteArray),
    (tlsLinkOf t sd lim).send b = (writeOp b).interp t.effects ∧
    (tlsLinkOf t sd lim).close = (do closeOp.interp t.effects; sd)) ∧
  (∀ (p : Prog Unit) (w : World), run p w = ((p.interp modelEffects).run w).run) ∧
  (∀ (data sec : ByteArray) (kl n : Nat) (w w' : World), w.st.failed = false →
    w.st.wr = some (dirAt sec kl n) → 0 < data.size → run (writeOp data) w = (.ok (), w') →
    w'.st.failed = false ∧ ∃ (rs : List WRec) (sec' : ByteArray) (n' : Nat),
      flat w'.out = flat w.out ++ wireOf kl rs ∧ w'.st.wr = some (dirAt sec' kl n') ∧
      appData rs = data.data.toList ∧ (∀ r ∈ rs, r.ty = 23 ∨ IsKU r)) ∧
  (∀ (data sec : ByteArray) (kl n : Nat) (w : World), w.st.failed = false →
    w.st.wr = some (dirAt sec kl n) → n < keyRecordLimit → w.st.kuSent < maxKeyUpdates →
    data.size < 2 ^ 37 → (run (writeOp data) w).1 = .ok ()) ∧
  (∀ (sec : ByteArray) (kl n : Nat) (w : World), w.st.failed = false →
    w.st.wr = some (dirAt sec kl n) → n < keyRecordLimit →
    run closeOp w = (.ok (), { w with
      out := w.out ++ [sealedRun sec kl n [(21, alertBody 0)]]
      st := { w.st with wr := some (dirAt sec kl (n + 1)) } })) ∧
  (∀ (pre : ByteArray) (kl : Nat) (D : List UInt8) (room : Bool) (t : Bool) (ms : Nat)
    (total : Option Nat), OkPres (Wire pre kl D room) (readOp t ms total))

theorem tlsContract : TlsContract :=
  ⟨fun t sd lim b => ⟨tlsLinkOf_send t sd lim b, tlsLinkOf_close t sd lim⟩,
   fun p w => run_eq_interp p w,
   fun data sec kl n w w' hf hwr hd h => by
     obtain ⟨h1, rs, sec', n', h2, h3, h4, h5, -⟩ := writeOp_wire data sec kl n w w' hf hwr hd h
     exact ⟨h1, rs, sec', n', h2, h3, h4, h5⟩,
   fun data sec kl n w hf hwr hn hk hs => writeOp_ok data sec kl n w hf hwr hn hk hs,
   fun sec kl n w hf hwr hn => closeOp_sends sec kl n w hf hwr hn,
   fun pre kl D room t ms total => readOp_okPres (wire_readClosed pre kl D room) t ms total⟩

end LeanNginx.Spec
