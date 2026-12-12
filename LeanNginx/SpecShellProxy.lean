import LeanNginx.SpecShell

/-!
# The reverse proxy, run over the model

`Shell.proxyRequest` (what `lnginx` runs for `proxy_pass`) over the pure model: whatever the
upstream sends, whenever its connection fails or its reads time out, and whichever writes fail.
At most one connection attempt and one request; the request written is `proxyHead` of the fields
`proxyPlan` chose, then the body; the client gets the upstream's interim heads (never on HTTP/1.0),
then one final head, then exactly what `RelaySt.feed` decides over the bytes that follow the
upstream's final head; or, when the upstream fails before a final head, nginx's 502/504 page; and
the upstream connection is closed last.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace LeanNginx.Spec

open LeanNginx LeanNginx.Shell LeanNginx.Model LeanNginx.Proofs

variable (S : Snap)

/-- Events of the proxy between its request and its close: reads on upstream `i`, writes to
the client. -/
def UpEvs (i : Nat) (ch : Chan) (es : List Ev) : Prop :=
  ∀ e ∈ es, (∃ rx, e = .recv (.up i) rx) ∨ ∃ b, e = .send ch b

theorem upEvs_append {i : Nat} {ch : Chan} {a b : List Ev} :
    UpEvs i ch (a ++ b) ↔ UpEvs i ch a ∧ UpEvs i ch b := by
  simp only [UpEvs, List.mem_append]
  exact ⟨fun h => ⟨fun e he => h e (.inl he), fun e he => h e (.inr he)⟩,
    fun h e he => he.elim (h.1 e) (h.2 e)⟩

theorem upEvs_nil (i : Nat) (ch : Chan) : UpEvs i ch [] := fun _ h => absurd h List.not_mem_nil

theorem upEvs_reads {i : Nat} {ch : Chan} {es : List Ev} (h : Reads (.up i) es) : UpEvs i ch es :=
  fun e he => .inl (h e he)

theorem upEvs_sends {i : Nat} {ch : Chan} {es : List Ev} (h : Sends ch es) : UpEvs i ch es :=
  fun e he => .inr (h e he)

theorem upEvs_noIn {i : Nat} {ch : Chan} (hc : ClientCh ch) {es : List Ev} (h : UpEvs i ch es) :
    NoIn ch es := by
  intro e he
  rcases h e he with ⟨rx, rfl⟩ | ⟨b, rfl⟩
  · refine ⟨fun r h => ?_, fun h => ?_⟩
    · cases h; exact hc i rfl
    · cases h
  · exact ⟨fun r h => (by cases h), fun h => (by cases h)⟩

theorem upOnly_upEvs {i : Nat} {ch : Chan} (hc : ClientCh ch) {es : List Ev} (h : UpEvs i ch es) :
    upOnly es = es.filter (fun e => match e with | .recv _ _ => true | _ => false) ∧
      Reads (.up i) (upOnly es) := by
  induction es with
  | nil => exact ⟨rfl, reads_nil _⟩
  | cons e es ih =>
    obtain ⟨h1, h2⟩ := ih (fun e' he' => h e' (by simp [he']))
    rcases h e (by simp) with ⟨rx, rfl⟩ | ⟨b, rfl⟩
    · refine ⟨by simp [upOnly, Ev.isUp, List.filter_cons, ← h1], ?_⟩
      have : upOnly (.recv (.up i) rx :: es) = .recv (.up i) rx :: upOnly es := by
        simp [upOnly, Ev.isUp, List.filter_cons]
      rw [this]
      exact reads_cons.mpr ⟨⟨rx, rfl⟩, h2⟩
    · cases ch with
      | up j => exact absurd rfl (hc j)
      | _ => exact ⟨by simpa [upOnly, Ev.isUp, List.filter_cons] using h1,
          by simpa [upOnly, Ev.isUp, List.filter_cons] using h2⟩

theorem upOnly_reads_of_upEvs {i : Nat} {ch : Chan} (hc : ClientCh ch) {es : List Ev}
    (h : UpEvs i ch es) : Reads (.up i) (upOnly es) := (upOnly_upEvs hc h).2

theorem txData_up_send {ch : Chan} (hc : ClientCh ch) (i : Nat) (b : ByteArray) (es : List Ev) :
    txData ch (.send (.up i) b :: es) = txData ch es := by
  have : (Chan.up i = ch) = False := propext ⟨fun h => hc i h.symm, False.elim⟩
  simp [txData, this]

theorem txData_up_close (ch : Chan) (i : Nat) (es : List Ev) :
    txData ch (.close (.up i) :: es) = txData ch es := by simp [txData]

theorem ba_toList_loop (bs : ByteArray) :
    ∀ n i r, bs.size - i = n → ByteArray.toList.loop bs i r = r.reverse ++ bs.data.toList.drop i := by
  intro n
  induction n with
  | zero =>
    intro i r h
    rw [ByteArray.toList.loop, if_neg (by omega),
      List.drop_eq_nil_of_le (by rw [← size_eq]; omega), List.append_nil]
  | succ n ih =>
    intro i r h
    have hlt : i < bs.data.toList.length := by rw [← size_eq]; omega
    rw [ByteArray.toList.loop, if_pos (by omega), ih (i + 1) _ (by omega),
      List.drop_eq_getElem_cons hlt]
    have hlt' : i < bs.data.size := by rw [← Array.length_toList]; exact hlt
    simp [ByteArray.get!, getElem!_pos bs.data i hlt']

/-- `ByteArray.toList` is the list of the bytes. -/
theorem ba_toList (bs : ByteArray) : bs.toList = bs.data.toList := by
  unfold ByteArray.toList
  rw [ba_toList_loop bs _ 0 [] rfl]
  simp

/-! ## The upstream's response head -/

/-- `readUpHead` only reads the upstream; the head it returns, the empty line and the rest are
exactly the bytes it held and read. -/
theorem sat_readUpHead (i : Nat) (sc : Bytes) (sni : Option Bytes) (dl : Nat) :
    ∀ fuel buf scan, Sat (readUpHead (mops S) (mLink (.up i) sc sni) dl fuel buf scan)
      (fun r es => Reads (.up i) es ∧ ∀ h rest, r = .ok (.ok h rest) →
        ∃ sep, buf.data.toList ++ rxData (.up i) es = h.data.toList ++ sep ++ rest.data.toList) := by
  intro fuel
  induction fuel with
  | zero =>
    intro buf scan
    unfold readUpHead
    split
    · rename_i h rest hs
      refine Sat.pure ⟨reads_nil _, fun h' rest' hr => ?_⟩
      cases hr
      obtain ⟨sep, hb, -⟩ := (upHeadStep_spec buf scan).1 _ _ hs
      exact ⟨sep, by simpa [rxData] using hb⟩
    · exact Sat.pure ⟨reads_nil _, fun _ _ h => by cases h⟩
    · exact Sat.pure ⟨reads_nil _, fun _ _ h => by cases h⟩
  | succ n ih =>
    intro buf scan
    unfold readUpHead
    split
    · rename_i h rest hs
      refine Sat.pure ⟨reads_nil _, fun h' rest' hr => ?_⟩
      cases hr
      obtain ⟨sep, hb, -⟩ := (upHeadStep_spec buf scan).1 _ _ hs
      exact ⟨sep, by simpa [rxData] using hb⟩
    · exact Sat.pure ⟨reads_nil _, fun _ _ h => by cases h⟩
    · refine Sat.bind (sat_monoMs S) (fun t es1 h1 => ?_)
        (fun e es1 h1 => by obtain ⟨_, t, ht⟩ := h1; cases ht)
      obtain ⟨rfl, -⟩ := h1
      split
      · exact Sat.pure ⟨reads_nil _, fun _ _ h => by cases h⟩
      · refine Sat.bind (sat_recv (.up i) sc sni _) (fun x es2 h2 => ?_) (fun e es2 h2 => ?_)
        · obtain ⟨rx, rfl, hrx⟩ := h2
          split
          · exact Sat.pure ⟨by simpa using reads_one _ rx, fun _ _ h => by cases h⟩
          · exact Sat.pure ⟨by simpa using reads_one _ rx, fun _ _ h => by cases h⟩
          · rename_i d
            have hrxd : rx = .data d := by cases rx <;> simp_all [Rx.result]
            subst hrxd
            refine Sat.mono (ih _ _) (fun r es3 h3 => ⟨?_, fun h rest hr => ?_⟩)
            · simpa using reads_append.mpr ⟨reads_one _ _, h3.1⟩
            · obtain ⟨sep, hs⟩ := h3.2 h rest hr
              refine ⟨sep, ?_⟩
              rw [← hs]
              simp [rxData, ba_append_toList]
        · obtain ⟨rx, rfl, _⟩ := h2
          exact ⟨reads_one _ rx, fun _ _ h => by cases h⟩

theorem interims_wire {minor code : Nat} {ihs : List (Bytes × Bytes)} {hd : Bytes}
    (hv : upstreamVerdict hd = .interim code ihs) : Interims minor (interimWire minor code ihs) := by
  unfold interimWire
  split
  · exact .inl rfl
  · rename_i hm
    obtain ⟨h1, h2, -⟩ := upstreamVerdict_interim hd code ihs hv
    exact .inr ⟨by simpa using hm, [(code, relayable ihs)], by simp, by simp; exact ⟨h1, h2⟩⟩

/-- `readFinal`: upstream reads, and to the client only interim heads (none to HTTP/1.0). A final
head it returns is a final `upstreamVerdict` of bytes read, and `rest` is what followed it. -/
theorem sat_readFinal (cx : Shell.Ctx) (ch : Chan) (sc : Bytes) (sni : Option Bytes)
    (i : Nat) (sc' : Bytes) (sni' : Option Bytes) (minor dl : Nat) :
    ∀ n buf, Sat (readFinal (mops S) cx (mLink ch sc sni) (mLink (.up i) sc' sni') minor dl n buf)
      (fun r es => UpEvs i ch es ∧ Interims minor (txData ch es) ∧
        ∀ code hs fr rest, r = .ok (.ok (code, hs, fr, rest)) →
          ∃ hd pre sep, upstreamVerdict hd = .final code hs fr ∧
            buf.data.toList ++ rxData (.up i) es = pre ++ hd ++ sep ++ rest.data.toList) := by
  intro n
  induction n with
  | zero =>
    intro buf
    unfold readFinal
    exact Sat.pure ⟨upEvs_nil _ _, interims_nil _, fun _ _ _ _ h => by cases h⟩
  | succ n ih =>
    intro buf
    unfold readFinal
    refine Sat.bind (sat_readUpHead S i sc' sni' dl _ _ _) (fun u es1 h1 => ?_)
      (fun e es1 h1 => ⟨upEvs_reads h1.1, by rw [txData_reads h1.1]; exact interims_nil _,
        fun _ _ _ _ h => by cases h⟩)
    obtain ⟨hr1, hc1⟩ := h1
    have hu : UpEvs i ch es1 := upEvs_reads hr1
    have ht : txData ch es1 = [] := txData_reads hr1
    have hrx : ∀ es3, rxData (.up i) (es1 ++ es3) = rxData (.up i) es1 ++ rxData (.up i) es3 :=
      fun es3 => rxData_append _ _ _
    split
    · rename_i hd rest
      obtain ⟨sep0, hsep0⟩ := hc1 hd rest rfl
      cases hv : upstreamVerdict hd.toList with
      | interim code ihs =>
        rw [ba_toList] at hv
        dsimp only
        have hI := interims_wire (minor := minor) hv
        have hcomb : ∀ es3 hd' pre sep (rest' : ByteArray),
            rest.data.toList ++ rxData (.up i) es3 = pre ++ hd' ++ sep ++ rest'.data.toList →
            buf.data.toList ++ rxData (.up i) (es1 ++ es3) =
              (hd.data.toList ++ sep0 ++ pre) ++ hd' ++ sep ++ rest'.data.toList := by
          intro es3 hd' pre sep rest' h
          rw [hrx, ← List.append_assoc, hsep0]
          simp only [List.append_assoc] at h ⊢
          rw [h]
        split
        · refine Sat.mono (ih rest) (fun r es2 h2 => ⟨upEvs_append.mpr ⟨hu, h2.1⟩,
            by rw [txData_append, ht]; exact h2.2.1, fun code hs fr rest' hr => ?_⟩)
          obtain ⟨hd', pre, sep, hv', he⟩ := h2.2.2 code hs fr rest' hr
          exact ⟨hd', _, sep, hv', hcomb es2 hd' pre sep rest' he⟩
        · refine Sat.bind (sat_sendB ch sc sni _) (fun _ es2 h2 => ?_)
            (fun e es2 h2 => ?_)
          · subst h2
            refine Sat.mono (ih rest) (fun r es3 h3 => ⟨?_, ?_, fun code hs fr rest' hr => ?_⟩)
            · exact upEvs_append.mpr ⟨hu, upEvs_append.mpr ⟨upEvs_sends (sends_one ch _), h3.1⟩⟩
            · have : txData ch (es1 ++ ([.send ch (bytesOf (interimWire minor code ihs))] ++ es3)) =
                  interimWire minor code ihs ++ txData ch es3 := by
                simp [txData_append, ht, txData, bytesOf_toList]
              rw [this]
              exact interims_append hI h3.2.1
            · obtain ⟨hd', pre, sep, hv', he⟩ := h3.2.2 code hs fr rest' hr
              refine ⟨hd', hd.data.toList ++ sep0 ++ pre, sep, hv', ?_⟩
              have := hcomb es3 hd' pre sep rest' he
              simpa [rxData_append, rxData] using this
          · subst h2
            refine ⟨upEvs_append.mpr ⟨hu, upEvs_sends (sends_one ch _)⟩, ?_, fun _ _ _ _ h => by cases h⟩
            have : txData ch (es1 ++ [.send ch (bytesOf (interimWire minor code ihs))]) =
                interimWire minor code ihs := by
              simp [txData_append, ht, txData, bytesOf_toList]
            rw [this]; exact hI
      | final code hs fr =>
        rw [ba_toList] at hv
        dsimp only
        refine Sat.pure ⟨by simpa using hu, by rw [List.append_nil, ht]; exact interims_nil minor,
          fun code' hs' fr' rest' hr => ?_⟩
        cases hr
        refine ⟨hd.data.toList, [], sep0, hv, ?_⟩
        simpa using hsep0
      | bad =>
        dsimp only
        exact Sat.pure ⟨by simpa using hu, by rw [List.append_nil, ht]; exact interims_nil minor,
          fun _ _ _ _ h => by cases h⟩
    all_goals exact Sat.pure ⟨by simpa using hu, by rw [List.append_nil, ht]; exact interims_nil minor,
      fun _ _ _ _ h => by cases h⟩

/-- The request bytes written upstream. -/
def reqBytes (method target : Bytes) (fields : List (Bytes × Bytes)) (body : ByteArray) : ByteArray :=
  bytesOf (proxyHead method target fields) ++ body

/-- `askUpstream` writes the request (head, then body) once, first; then reads the upstream and
sends the client interim heads; any failure is caught (the answer is then 502). -/
theorem sat_askUpstream (cx : Shell.Ctx) (ch : Chan) (sc : Bytes) (sni : Option Bytes) (i : Nat)
    (req : Request) (body : ByteArray) (up : Upstream) (target method : Bytes)
    (fields : List (Bytes × Bytes)) :
    Sat (askUpstream (mops S) cx (mLink ch sc sni) (mLink (.up i) b!"http" none) req body up target
        method fields)
      (fun r es => (∃ E, es = .send (.up i) (reqBytes method target fields body) :: E ∧
          UpEvs i ch E ∧ Interims req.minor (txData ch E) ∧
          ∀ code hs fr rest, r = .ok (.ok (code, hs, fr, rest)) →
            ∃ hd pre sep, upstreamVerdict hd = .final code hs fr ∧
              rxData (.up i) E = pre ++ hd ++ sep ++ rest.data.toList) ∧
        ∀ x, r ≠ .error x) := by
  unfold askUpstream
  refine Sat.tryCatch (Q1 := fun r es => ∃ E, es = .send (.up i) (reqBytes method target fields body) :: E ∧
          UpEvs i ch E ∧ Interims req.minor (txData ch E) ∧
          ∀ code hs fr rest, r = .ok (.ok (code, hs, fr, rest)) →
            ∃ hd pre sep, upstreamVerdict hd = .final code hs fr ∧
              rxData (.up i) E = pre ++ hd ++ sep ++ rest.data.toList) ?_
    (fun a es1 h1 => ⟨h1, fun x h => by cases h⟩)
    (fun e es1 h1 => Sat.bind (sat_warn S _) (fun _ es2 h2 => by
        obtain ⟨rfl, -⟩ := h2
        obtain ⟨E, hE, hu, hi, -⟩ := h1
        exact Sat.pure ⟨⟨E, by simp [hE], hu, hi, fun _ _ _ _ h => by cases h⟩, fun x h => by cases h⟩)
      (fun e' es2 h2 => by cases h2.2))
  refine Sat.bind (sat_send (.up i) b!"http" none _) (fun _ es1 h1 => ?_)
    (fun e es1 h1 => ⟨[], by rw [h1]; rfl, upEvs_nil _ _, interims_nil _, fun _ _ _ _ h => by cases h⟩)
  subst h1
  refine Sat.bind (sat_monoMs S) (fun t es2 h2 => ?_) (fun e es2 h2 => by obtain ⟨_, t, ht⟩ := h2; cases ht)
  obtain ⟨rfl, -⟩ := h2
  refine Sat.mono (sat_readFinal S cx ch sc sni i b!"http" none req.minor _ _ _) (fun r es3 h3 => ?_)
  refine ⟨es3, by simp [reqBytes], h3.1, h3.2.1, fun code hs fr rest hr => ?_⟩
  obtain ⟨hd, pre, sep, hv, he⟩ := h3.2.2 code hs fr rest hr
  exact ⟨hd, pre, sep, hv, by simpa using he⟩

/-! ## The body relay -/

theorem take_min_size (d : ByteArray) (k : Nat) :
    d.data.toList.take (min k d.size) = d.data.toList.take k := by
  rcases Nat.le_total k d.size with h | h
  · rw [Nat.min_eq_left h]
  · rw [Nat.min_eq_right h, List.take_of_length_le (Nat.le_of_eq (size_eq d).symm),
      List.take_of_length_le (by rw [← size_eq]; exact h)]

theorem sat_sendRelayOut (ch : Chan) (sc : Bytes) (sni : Option Bytes) (d : ByteArray)
    (out : RelayOut) :
    Sat (sendRelayOut (mLink ch sc sni) d out) (fun _ es => Sends ch es ∧ txData ch es = out.bytes d) := by
  cases out with
  | «prefix» k =>
    unfold sendRelayOut
    dsimp only
    have hb : (if min k d.size == d.size then d else d.extract 0 (min k d.size)).data.toList =
        d.data.toList.take k := by
      rw [← take_min_size d k]
      split
      · rename_i h
        have : min k d.size = d.size := by simpa using h
        rw [this, List.take_of_length_le (Nat.le_of_eq (size_eq d).symm)]
      · rw [ba_extract_toList, List.extract_eq_take_drop]; simp
    split
    · refine Sat.bind (sat_send ch sc sni _) (fun _ es1 h1 => ?_) (fun e es1 h1 => ?_)
      · subst h1
        exact Sat.pure ⟨by simpa using sends_one ch _, by simpa [txData, RelayOut.bytes] using hb⟩
      · subst h1
        exact ⟨sends_one ch _, by simpa [txData, RelayOut.bytes] using hb⟩
    · rename_i hk
      refine Sat.pure ⟨sends_nil ch, ?_⟩
      have : min k d.size = 0 := by omega
      simp only [txData, RelayOut.bytes]
      rw [← take_min_size d k, this, List.take_zero]
  | data b =>
    unfold sendRelayOut
    dsimp only
    by_cases h : b.isEmpty = true
    · rw [if_pos h]
      exact Sat.pure ⟨sends_nil ch, by simp [txData, RelayOut.bytes]; simpa using h⟩
    · rw [if_neg h]
      refine Sat.bind (sat_sendB ch sc sni _) (fun _ es1 h1 => ?_) (fun e es1 h1 => ?_)
      · subst h1
        exact Sat.pure ⟨by simpa using sends_one ch _, by simp [txData, bytesOf_toList, RelayOut.bytes]⟩
      · subst h1
        exact ⟨sends_one ch _, by simp [txData, bytesOf_toList, RelayOut.bytes]⟩

theorem relay_run_waiting {st : RelaySt} (h : st.waiting = true) (d : ByteArray) (ds : List ByteArray) :
    RelaySt.run st (d :: ds) =
      (((st.feed d).1.run ds).1, (st.feed d).2.bytes d ++ ((st.feed d).1.run ds).2) := by
  simp [RelaySt.run, h]

theorem rxPieces_sends {i : Nat} {ch : Chan} (hc : ClientCh ch) {es : List Ev} (h : Sends ch es) :
    rxPieces (.up i) es = [] := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨b, rfl⟩ := h e (by simp)
    simp only [rxPieces]
    exact ih (fun e' he' => h e' (by simp [he']))

theorem txData_reads_up {ch : Chan} (i : Nat) (rx : Rx) (es : List Ev) :
    txData ch (.recv (.up i) rx :: es) = txData ch es := by simp [txData]

/-! ### The relay's reference: what the client gets of the upstream's pieces -/

/-- What the client gets of one upstream piece `d` in relay state `st`: the bytes `RelaySt.feed`
says to send, or, when the body is re-chunked for the client (`chunked`, `chunkOut`), those bytes
as one chunk followed by the last chunk if the body ends with this piece (`RelaySt.feedChunked`). -/
def relayPieceWire (chunked : Bool) (st : RelaySt) (d : ByteArray) : Bytes :=
  if chunked then (st.feedChunked d).2 else (st.feed d).2.bytes d

/-- The relay over the pieces read, while it is `waiting`: the final state and the bytes the client
gets. Not re-chunked, this is `RelaySt.run` (`relayRunW_plain`). -/
def relayRunW (chunked : Bool) : RelaySt → List ByteArray → RelaySt × Bytes
  | st, [] => (st, [])
  | st, d :: ds =>
    if st.waiting then
      ((relayRunW chunked (st.feed d).1 ds).1, relayPieceWire chunked st d ++ (relayRunW chunked (st.feed d).1 ds).2)
    else (st, [])

/-- The relay over the pieces read and then, if `eof`, the upstream's close: the state becomes
`RelaySt.close` of the state the pieces left (a close-delimited body is then complete, a counted
or chunked one that has not ended is broken), and a re-chunked body gets the last chunk exactly
when that close completed it (`RelaySt.eofChunked`). -/
def relayRunE (chunked : Bool) (st : RelaySt) (ps : List ByteArray) (eof : Bool) : RelaySt × Bytes :=
  if eof then
    ((relayRunW chunked st ps).1.close,
      (relayRunW chunked st ps).2 ++ (if chunked then (relayRunW chunked st ps).1.eofChunked.2 else []))
  else relayRunW chunked st ps

/-- Did `es` read the close of `ch`? -/
def eofIn (ch : Chan) : List Ev → Bool
  | [] => false
  | .recv c .eof :: es => decide (c = ch) || eofIn ch es
  | _ :: es => eofIn ch es

theorem eofIn_append (ch : Chan) (a b : List Ev) : eofIn ch (a ++ b) = (eofIn ch a || eofIn ch b) := by
  induction a with
  | nil => simp [eofIn]
  | cons e es ih =>
    cases e with
    | recv c r => cases r <;> simp [eofIn, ih, Bool.or_assoc]
    | _ => simp [eofIn, ih]

theorem eofIn_sends {ch c : Chan} {es : List Ev} (h : Sends c es) : eofIn ch es = false := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨b, rfl⟩ := h e (by simp)
    simp only [eofIn]
    exact ih (fun e' he' => h e' (by simp [he']))

/-- Not re-chunked, the relay is `RelaySt.run`. -/
theorem relayRunW_plain : ∀ (st : RelaySt) (ps : List ByteArray), relayRunW false st ps = RelaySt.run st ps
  | st, [] => rfl
  | st, d :: ds => by
    simp only [relayRunW, RelaySt.run, relayPieceWire, Bool.false_eq_true, if_false, relayRunW_plain]

theorem relayRunE_cons {st : RelaySt} (hw : st.waiting = true) (c : Bool) (d : ByteArray)
    (ds : List ByteArray) (eof : Bool) :
    relayRunE c st (d :: ds) eof =
      ((relayRunE c (st.feed d).1 ds eof).1, relayPieceWire c st d ++ (relayRunE c (st.feed d).1 ds eof).2) := by
  cases eof <;> simp [relayRunE, relayRunW, hw]

theorem relayRunE_idle {st : RelaySt} (hw : st.waiting = false) (c : Bool) (ps : List ByteArray) :
    relayRunE c st ps false = (st, []) := by
  cases ps <;> simp [relayRunE, relayRunW, hw]

theorem relayRunE_one_end {st : RelaySt} (hw : st.waiting = true) (c : Bool) (d : ByteArray) :
    relayRunE c st [d] false = ((st.feed d).1, relayPieceWire c st d) := by
  simp [relayRunE, relayRunW, hw]

theorem relayRunE_one_eof {st : RelaySt} (hw : st.waiting = true) (c : Bool) (d : ByteArray) :
    relayRunE c st [d] true = ((st.feed d).1.close,
      relayPieceWire c st d ++ (if c then (st.feed d).1.eofChunked.2 else [])) := by
  simp [relayRunE, relayRunW, hw]

theorem chunkWire_take (d : ByteArray) (k : Nat) (hk : 0 < min k d.size) :
    chunkWire (d.data.toList.take k) =
      chunkHead (min k d.size) ++ (d.extract 0 (min k d.size)).data.toList ++ crlf := by
  have hlen : (d.data.toList.take k).length = min k d.size := by simp
  have hne : (d.data.toList.take k).isEmpty = false := by
    cases h : d.data.toList.take k with
    | nil => rw [h] at hlen; simp at hlen; omega
    | cons _ _ => rfl
  rw [chunkWire, if_neg (by simp [hne]), hlen, ba_extract_toList, List.extract_eq_take_drop]
  simp

/-- `sendRelayChunk` writes, in one write, the piece's bytes as a chunk and the last chunk if
`fin`. -/
theorem sat_sendRelayChunk (ch : Chan) (sc : Bytes) (sni : Option Bytes) (d : ByteArray)
    (out : RelayOut) (fin : Bool) :
    Sat (sendRelayChunk (mLink ch sc sni) d out fin) (fun _ es => Sends ch es ∧
      txData ch es = chunkWire (out.bytes d) ++ (if fin then lastChunk else [])) := by
  cases out with
  | «prefix» k =>
    unfold sendRelayChunk
    dsimp only
    split
    · rename_i hk
      refine Sat.bind (sat_send ch sc sni _) (fun _ es1 h1 => ?_) (fun e es1 h1 => ?_)
      · subst h1
        refine Sat.pure ⟨by simpa using sends_one ch _, ?_⟩
        simp only [txData, if_pos, List.append_nil, RelayOut.bytes, chunkWire_take d k hk]
        simp [ba_append_toList, bytesOf_toList]
      · subst h1
        refine ⟨sends_one ch _, ?_⟩
        simp only [txData, if_pos, List.append_nil, RelayOut.bytes, chunkWire_take d k hk]
        simp [ba_append_toList, bytesOf_toList]
    · rename_i hk
      have h0 : d.data.toList.take k = [] := by
        rw [List.take_eq_nil_iff]
        rcases Nat.eq_zero_or_pos k with h | h
        · exact .inl h
        · right; apply List.eq_nil_of_length_eq_zero; rw [← size_eq]; omega
      by_cases hf : fin = true
      · rw [if_pos hf]
        refine Sat.bind (sat_sendB ch sc sni _) (fun _ es1 h1 => ?_) (fun e es1 h1 => ?_)
        · subst h1
          exact Sat.pure ⟨by simpa using sends_one ch _,
            by simp [txData, bytesOf_toList, RelayOut.bytes, h0, chunkWire, hf]⟩
        · subst h1
          exact ⟨sends_one ch _, by simp [txData, bytesOf_toList, RelayOut.bytes, h0, chunkWire, hf]⟩
      · rw [if_neg hf]
        exact Sat.pure ⟨sends_nil ch, by simp [txData, RelayOut.bytes, h0, chunkWire, hf]⟩
  | data b =>
    unfold sendRelayChunk
    dsimp only
    by_cases he : (chunkWire b ++ (if fin then lastChunk else [])).isEmpty = true
    · rw [if_pos he]
      exact Sat.pure ⟨sends_nil ch, by simp [txData, RelayOut.bytes]; simpa using he⟩
    · rw [if_neg he]
      refine Sat.bind (sat_sendB ch sc sni _) (fun _ es1 h1 => ?_) (fun e es1 h1 => ?_)
      · subst h1
        exact Sat.pure ⟨by simpa using sends_one ch _, by simp [txData, bytesOf_toList, RelayOut.bytes]⟩
      · subst h1
        exact ⟨sends_one ch _, by simp [txData, bytesOf_toList, RelayOut.bytes]⟩

/-- One piece: the client gets `relayPieceWire` of it. -/
theorem sat_sendPiece (ch : Chan) (sc : Bytes) (sni : Option Bytes) (chunked : Bool) (st : RelaySt)
    (d : ByteArray) :
    Sat (sendPiece (mLink ch sc sni) chunked st d)
      (fun _ es => Sends ch es ∧ txData ch es = relayPieceWire chunked st d) := by
  unfold sendPiece
  cases chunked with
  | true =>
    simp only [if_true]
    exact Sat.mono (sat_sendRelayChunk ch sc sni d _ _) (fun r es h =>
      ⟨h.1, by rw [h.2]; simp [relayPieceWire, RelaySt.feedChunked]⟩)
  | false =>
    simp only [Bool.false_eq_true, if_false]
    exact Sat.mono (sat_sendRelayOut ch sc sni d _) (fun r es h =>
      ⟨h.1, by rw [h.2]; simp [relayPieceWire]⟩)

/-- The upstream's close: a re-chunked body gets `RelaySt.eofChunked`'s bytes; the relay is
complete only if `RelaySt.close` says so. -/
theorem sat_relayEof (ch : Chan) (sc : Bytes) (sni : Option Bytes) (chunked : Bool) (st : RelaySt)
    (acc : Nat) :
    Sat (relayEof (mLink ch sc sni) chunked st acc)
      (fun r es => Sends ch es ∧ txData ch es = (if chunked then st.eofChunked.2 else []) ∧
        ∀ n, r = .ok (n, true) → st.close.complete = true) := by
  unfold relayEof
  by_cases hcond : (chunked && !st.eofChunked.2.isEmpty) = true
  · rw [if_pos hcond]
    have hc1 : chunked = true := by simp at hcond; exact hcond.1
    refine Sat.bind (sat_sendB ch sc sni _) (fun _ es1 h1 => ?_) (fun e es1 h1 => ?_)
    · subst h1
      exact Sat.pure ⟨by simpa using sends_one ch _, by simp [txData, bytesOf_toList, hc1],
        fun n h => by simp only [Except.ok.injEq, Prod.mk.injEq] at h; exact h.2⟩
    · subst h1
      exact ⟨sends_one ch _, by simp [txData, bytesOf_toList, hc1], fun n h => by cases h⟩
  · rw [if_neg hcond]
    have hz : (if chunked then st.eofChunked.2 else []) = [] := by
      cases chunked
      · rfl
      · simp at hcond; simp [hcond]
    exact Sat.pure ⟨sends_nil ch, by simp [txData, hz],
      fun n h => by simp only [Except.ok.injEq, Prod.mk.injEq] at h; exact h.2⟩

theorem rx_result_eof {rx : Rx} (h : rx.result = .ok (some none)) : rx = .eof := by
  cases rx <;> simp_all [Rx.result]

theorem rx_result_data {rx : Rx} {d : ByteArray} (h : rx.result = .ok (some (some d))) : rx = .data d := by
  cases rx <;> simp_all [Rx.result]

theorem rx_result_none {rx : Rx} (h : rx.result = .ok none) : rx = .timeout := by
  cases rx <;> simp_all [Rx.result]

theorem rx_result_err {rx : Rx} {e : IO.Error} (h : rx.result = .error e) : rx = .err := by
  cases rx <;> simp_all [Rx.result]

/-- **The relay sends exactly what `RelaySt.feed` decides** (re-chunked when `chunked`).
Whatever happens (the upstream closes, times out, fails, or a write to the client fails), the
bytes written to the client are `relayRunE` over the first piece and the data pieces read from
the upstream, and the upstream's close if it was read; the relay reports a complete body only
when that run ends `finished`. -/
theorem sat_relayLoop (ch : Chan) (hc : ClientCh ch) (sc : Bytes) (sni : Option Bytes) (i : Nat)
    (sc' : Bytes) (sni' : Option Bytes) (chunked : Bool) :
    ∀ fuel st piece acc,
      Sat (relayLoop (mLink (.up i) sc' sni') (mLink ch sc sni) chunked fuel st piece acc)
      (fun r es => UpEvs i ch es ∧
        txData ch es = (relayRunE chunked st (piece :: rxPieces (.up i) es) (eofIn (.up i) es)).2 ∧
        ∀ n, r = .ok (n, true) →
          (relayRunE chunked st (piece :: rxPieces (.up i) es) (eofIn (.up i) es)).1.complete = true) := by
  intro fuel
  induction fuel with
  | zero =>
    intro st piece acc
    unfold relayLoop
    split
    · rename_i hw
      have hw' : st.waiting = false := by simpa using hw
      exact Sat.pure ⟨upEvs_nil _ _, by simp [relayRunE_idle hw', txData, rxPieces, eofIn],
        fun n h => by
          simp only [Except.ok.injEq, Prod.mk.injEq] at h
          simp [relayRunE_idle hw', rxPieces, eofIn, h.2]⟩
    · rename_i hw
      have hw' : st.waiting = true := by simpa using hw
      refine Sat.bind (sat_sendPiece ch sc sni chunked st piece) (fun n es1 h1 => ?_)
        (fun e es1 h1 => ⟨upEvs_sends h1.1, ?_, fun _ h => by cases h⟩)
      · have hp := rxPieces_sends (i := i) hc h1.1
        have he := eofIn_sends (ch := .up i) h1.1
        split
        · exact Sat.pure ⟨by simpa using upEvs_sends h1.1,
            by simp [hp, he, relayRunE_one_end hw', h1.2],
            fun m h => by
              simp only [Except.ok.injEq, Prod.mk.injEq] at h
              simp [hp, he, relayRunE_one_end hw', h.2]⟩
        · exact Sat.pure ⟨by simpa using upEvs_sends h1.1,
            by simp [hp, he, relayRunE_one_end hw', h1.2], fun m h => by simp at h⟩
      · rw [rxPieces_sends hc h1.1, eofIn_sends h1.1, relayRunE_one_end hw', h1.2]
  | succ k ih =>
    intro st piece acc
    unfold relayLoop
    split
    · rename_i hw
      have hw' : st.waiting = false := by simpa using hw
      exact Sat.pure ⟨upEvs_nil _ _, by simp [relayRunE_idle hw', txData, rxPieces, eofIn],
        fun n h => by
          simp only [Except.ok.injEq, Prod.mk.injEq] at h
          simp [relayRunE_idle hw', rxPieces, eofIn, h.2]⟩
    · rename_i hw
      have hw' : st.waiting = true := by simpa using hw
      refine Sat.bind (sat_sendPiece ch sc sni chunked st piece) (fun n es1 h1 => ?_)
        (fun e es1 h1 => ⟨upEvs_sends h1.1, ?_, fun _ h => by cases h⟩)
      · have hp := rxPieces_sends (i := i) hc h1.1
        have he := eofIn_sends (ch := .up i) h1.1
        split
        · exact Sat.pure ⟨by simpa using upEvs_sends h1.1,
            by simp [hp, he, relayRunE_one_end hw', h1.2],
            fun m h => by
              simp only [Except.ok.injEq, Prod.mk.injEq] at h
              simp [hp, he, relayRunE_one_end hw', h.2]⟩
        · rename_i hw2
          have hw2' : (st.feed piece).1.waiting = true := by simpa using hw2
          refine Sat.bind (sat_recv (.up i) sc' sni' _) (fun x es2 h2 => ?_) (fun e es2 h2 => ?_)
          · obtain ⟨rx, rfl, hrx⟩ := h2
            have hU2 : UpEvs i ch [.recv (.up i) rx] := fun e he => .inl ⟨rx, by simpa using he⟩
            split
            · rename_i d
              cases rx_result_data hrx.symm
              refine Sat.mono (ih _ d _) (fun r es3 h3 => ⟨?_, ?_, fun m hm => ?_⟩)
              · exact upEvs_append.mpr ⟨upEvs_sends h1.1, upEvs_append.mpr ⟨hU2, h3.1⟩⟩
              · simp only [txData_append, rxPieces_append, eofIn_append, hp, he, h1.2,
                  List.nil_append, Bool.false_or, relayRunE_cons hw']
                simp [txData, rxPieces, eofIn, h3.2.1]
              · have := h3.2.2 m hm
                simp only [rxPieces_append, eofIn_append, hp, he, List.nil_append, Bool.false_or,
                  relayRunE_cons hw']
                simpa [rxPieces, eofIn] using this
            · cases rx_result_eof hrx.symm
              have hrp : rxPieces (.up i) [.recv (.up i) .eof] = [] := by simp [rxPieces]
              have hre : eofIn (.up i) [.recv (.up i) .eof] = true := by simp [eofIn]
              refine Sat.mono (sat_relayEof ch sc sni chunked _ _) (fun r es3 h3 => ?_)
              have hp3 := rxPieces_sends (i := i) hc h3.1
              have he3 := eofIn_sends (ch := .up i) h3.1
              refine ⟨upEvs_append.mpr ⟨upEvs_sends h1.1, upEvs_append.mpr ⟨hU2, upEvs_sends h3.1⟩⟩,
                ?_, fun m h => ?_⟩
              · simp only [txData_append, rxPieces_append, eofIn_append, hp, he, hrp, hre, hp3, he3,
                  h1.2, h3.2.1, List.nil_append, List.append_nil, Bool.false_or, Bool.true_or,
                  Bool.or_false, relayRunE_one_eof hw']
                simp [txData]
              · simp only [rxPieces_append, eofIn_append, hp, he, hrp, hre, hp3, he3, List.nil_append,
                  List.append_nil, Bool.false_or, Bool.true_or, Bool.or_false, relayRunE_one_eof hw']
                exact h3.2.2 m h
            · cases rx_result_none hrx.symm
              refine Sat.pure ⟨upEvs_append.mpr ⟨upEvs_sends h1.1, hU2⟩, ?_, fun m h => by simp at h⟩
              simp [txData_append, rxPieces_append, eofIn_append, hp, he, h1.2, relayRunE_one_end hw',
                txData, rxPieces, eofIn]
          · obtain ⟨rx, rfl, hrx⟩ := h2
            cases rx_result_err hrx.symm
            refine ⟨upEvs_append.mpr ⟨upEvs_sends h1.1, fun e he => .inl ⟨.err, by simpa using he⟩⟩,
              ?_, fun _ h => by cases h⟩
            simp [txData_append, rxPieces_append, eofIn_append, hp, he, h1.2, relayRunE_one_end hw',
              txData, rxPieces, eofIn]
      · rw [rxPieces_sends hc h1.1, eofIn_sends h1.1, relayRunE_one_end hw', h1.2]

theorem sat_relayBody (cx : Shell.Ctx) (ch : Chan) (hc : ClientCh ch) (sc : Bytes)
    (sni : Option Bytes) (i : Nat) (sc' : Bytes) (sni' : Option Bytes) (mode : RelayMode)
    (rest : ByteArray) (chunked : Bool) :
    Sat (relayBody cx (mLink (.up i) sc' sni') (mLink ch sc sni) mode rest chunked)
      (fun r es => UpEvs i ch es ∧
        txData ch es = (relayRunE chunked (RelaySt.start mode) (rest :: rxPieces (.up i) es)
          (eofIn (.up i) es)).2 ∧
        (∀ n, r = .ok (n, true) →
          (relayRunE chunked (RelaySt.start mode) (rest :: rxPieces (.up i) es)
            (eofIn (.up i) es)).1.complete = true) ∧
        ∀ x, r ≠ .error x) := by
  unfold relayBody
  exact Sat.tryCatch (sat_relayLoop ch hc sc sni i sc' sni' chunked _ _ _ _)
    (fun a es h => ⟨h.1, h.2.1, h.2.2, fun x hx => by cases hx⟩)
    (fun e es h => Sat.pure ⟨by simpa using h.1, by simpa using h.2.1, fun n hn => by simp at hn,
      fun x hx => by cases hx⟩)

theorem sat_sendHeadOrClose (ch : Chan) (sc : Bytes) (sni : Option Bytes) (i : Nat) (H : Bytes) :
    Sat (tryCatch (sendB (mLink ch sc sni) H)
        (fun e => do closeConn (mLink (.up i) b!"http" none); throw e))
      (fun r es => (r = .ok () ∧ es = [.send ch (bytesOf H)]) ∨
        (es = [.send ch (bytesOf H), .close (.up i)] ∧ ∀ a, r ≠ .ok a)) := by
  refine Sat.tryCatch (sat_sendB ch sc sni H) (fun a es h => .inl ⟨rfl, h⟩) (fun e es h => ?_)
  subst h
  refine Sat.bind (sat_closeConn (.up i) _ _) (fun _ es' h' => ?_) (fun e' es' h' => by cases h'.2)
  obtain ⟨rfl, -⟩ := h'
  exact Sat.throw (.inr ⟨by simp, fun a h => by cases h⟩)

/-! ## A proxied request -/

theorem sat_connect (up : Upstream) :
    Sat ((mops S).connect up) (fun r es =>
      (∃ i, es = [.connect up i] ∧ r = .ok (mLink (.up i) b!"http" none)) ∨
      (es = [.connectFail up] ∧ ∀ l, r ≠ .ok l)) := by
  intro w hw
  show Inv (mConnect up w).2 ∧ ∃ es, (mConnect up w).2.tr = w.tr ++ es ∧
    ((∃ i, es = [.connect up i] ∧ (mConnect up w).1 = .ok (mLink (.up i) b!"http" none)) ∨
      (es = [.connectFail up] ∧ ∀ l, (mConnect up w).1 ≠ .ok l))
  unfold mConnect
  simp only [mk, ExceptT.mk]
  split
  · exact ⟨hw, _, rfl, .inl ⟨_, rfl, rfl⟩⟩
  · exact ⟨hw, _, rfl, .inr ⟨rfl, fun l h => by cases h⟩⟩

theorem noIn_up_send {ch : Chan} (i : Nat) (b : ByteArray) : NoIn ch [.send (.up i) b] := by
  intro e he; simp at he; subst he; exact ⟨fun r h => (by cases h), fun h => (by cases h)⟩

theorem noIn_up_close {ch : Chan} (hc : ClientCh ch) (i : Nat) : NoIn ch [.close (.up i)] := by
  intro e he; simp at he; subst he
  exact ⟨fun r h => (by cases h), fun h => by cases h; exact hc i rfl⟩

theorem noIn_connect {ch : Chan} (up : Upstream) (i : Nat) : NoIn ch [.connect up i] := by
  intro e he; simp at he; subst he; exact ⟨fun r h => (by cases h), fun h => (by cases h)⟩

theorem noIn_connectFail {ch : Chan} (up : Upstream) : NoIn ch [.connectFail up] := by
  intro e he; simp at he; subst he; exact ⟨fun r h => (by cases h), fun h => (by cases h)⟩

/-- Events that write nothing to the client and neither read nor close it can go before an
answer. -/
theorem answered_prefix {ch : Chan} {minor : Nat} {canKeep : Bool} {keepOK : Bool → Prop}
    {P es : List Ev} (hn : NoIn ch P) (ht : txData ch P = []) (h : Answered ch minor canKeep keepOK es) :
    Answered ch minor canKeep keepOK (P ++ es) := by
  obtain ⟨hn2, ints, hi, h2⟩ := h
  refine ⟨noIn_append.mpr ⟨hn, hn2⟩, ints, hi, ?_⟩
  rw [txData_append, ht, List.nil_append]
  exact h2

/-- What `proxyOn` does after connecting to upstream `i`: it writes the request once, first;
the upstream connection is closed last; in between only upstream reads and client writes. The
client gets the upstream's interim heads, then either nginx's 502/504 page (the upstream failed
before a final head), or one head built by `clientFields` from a final `upstreamVerdict` of the
bytes read (`relayFields`: `Transfer-Encoding: chunked` when the body is re-chunked for the
client, `chunkOut`), followed by exactly what `relayRunE` gives for the bytes after that head, the
pieces read and the upstream's close if it was read (unless writing the head failed). The client
connection is kept only if that relay ended complete and the head said where the body ends
(`Content-Length`, no body, or chunked). -/
def ProxyOnTrace (ch : Chan) (i : Nat) (reqB : ByteArray) (head : Bool)
    (adds : List (Bytes × Bytes)) (minor : Nat) (canKeep : Bool) (r : Except IO.Error Out)
    (es : List Ev) : Prop :=
  ∃ E, es = .send (.up i) reqB :: E ∧ Answered ch minor canKeep (KeepOK r) E ∧
    (∃ R, upOnly E = R ++ [.close (.up i)] ∧ Reads (.up i) R) ∧
    ((∃ A b, E = A ++ [.close (.up i), .send ch b] ∧ UpEvs i ch A ∧
        ∃ code fs bd, b.data.toList = renderHead code fs ++ bd ∧ (code = 502 ∨ code = 504)) ∨
     ∃ A B hd pre sep rest code hs fr base keep,
        upstreamVerdict hd = .final code hs fr ∧
        rxData (.up i) A = pre ++ hd ++ sep ++ rest.data.toList ∧
        E = A ++ .send ch (bytesOf (renderHead code
          (relayFields base code hs fr adds keep (chunkOut minor head fr)))) :: B ∧
        ((B = [.close (.up i)] ∧ ∀ o, r ≠ .ok o) ∨
         ∃ B', B = B' ++ [.close (.up i)] ∧ UpEvs i ch B' ∧
           txData ch B' = (relayRunE (chunkOut minor head fr) (RelaySt.start (relayMode head fr))
             (rest :: rxPieces (.up i) B') (eofIn (.up i) B')).2 ∧
           ∀ o, r = .ok o → o.keep = true →
             (relayRunE (chunkOut minor head fr) (RelaySt.start (relayMode head fr))
               (rest :: rxPieces (.up i) B') (eofIn (.up i) B')).1.complete = true ∧
             (fr.delimited || chunkOut minor head fr) = true))

theorem upstreamErrorCode_cases (e : UpFailure) : upstreamErrorCode e = 502 ∨ upstreamErrorCode e = 504 := by
  cases e <;> simp [upstreamErrorCode]

theorem sat_proxyOn (cx : Shell.Ctx) (ch : Chan) (hc : ClientCh ch) (sc : Bytes)
    (sni : Option Bytes) (i : Nat) (req : Request) (body : ByteArray) (up : Upstream)
    (target method : Bytes) (fields adds : List (Bytes × Bytes)) :
    Sat (proxyOn (mops S) cx (mLink ch sc sni) (mLink (.up i) b!"http" none) req body up target
        method fields adds)
      (ProxyOnTrace ch i (reqBytes method target fields body) (req.method == b!"HEAD") adds
        req.minor (cx.http.keepaliveTimeout != 0 && req.keepAlive)) := by
  unfold proxyOn
  dsimp only
  refine Sat.bind (sat_askUpstream S cx ch sc sni i req body up target method fields)
    (fun a es1 h1 => ?_) (fun e es1 h1 => absurd rfl (h1.2 e))
  obtain ⟨⟨E1, rfl, hu1, hi1, hv1⟩, -⟩ := h1
  have hn1 : NoIn ch E1 := upEvs_noIn hc hu1
  have hR1 : Reads (.up i) (upOnly E1) := upOnly_reads_of_upEvs hc hu1
  split
  · rename_i err
    refine Sat.bind (sat_closeConn (.up i) b!"http" none) (fun _ es2 h2 => ?_)
      (fun e es2 h2 => by cases h2.2)
    obtain ⟨rfl, -⟩ := h2
    refine Sat.mono (sat_sendErrorPage S ch sc sni cx _ (upstreamErrorCode err)
      (cx.http.keepaliveTimeout != 0 && req.keepAlive)) (fun r es3 h3 => ?_)
    obtain ⟨-, ⟨b, rfl⟩, fs, bd, htx, hh, ho⟩ := h3
    refine ⟨E1 ++ [.close (.up i), .send ch b], by simp, ?_, ⟨upOnly E1, ?_, hR1⟩,
      .inl ⟨E1, b, rfl, hu1, (upstreamErrorCode err), fs, bd, by simpa [txData] using htx,
        upstreamErrorCode_cases err⟩⟩
    · refine ⟨noIn_append.mpr ⟨hn1, ?_⟩, txData ch E1, hi1, .inr ⟨upstreamErrorCode err, fs, bd, false, ?_, hh,
        fun o hr hk => by rw [(ho o hr).1] at hk; exact hk⟩⟩
      · have : [Ev.close (.up i), Ev.send ch b] = [.close (.up i)] ++ [.send ch b] := rfl
        rw [this]
        exact noIn_append.mpr ⟨noIn_up_close hc i, sends_noIn (sends_one ch b)⟩
      · simpa [txData_append, txData] using htx
    · have : [Ev.close (.up i), Ev.send ch b] = [.close (.up i)] ++ [.send ch b] := rfl
      rw [upOnly_append, this, upOnly_append, upOnly_sends hc (sends_one ch b)]
      simp [upOnly, Ev.isUp]
  · rename_i code hs fr rest
    obtain ⟨hd, pre, sep, hvd, hrx⟩ := hv1 code hs fr rest rfl
    refine Sat.bind (Sat.tryCatch (Q1 := fun r es => es = [] ∧
        ∃ t, r = .ok (baseHeaders cx.http.serverTokens (httpDate t))) (Q := fun r es => es = [] ∧
        ∃ t, r = .ok (baseHeaders cx.http.serverTokens (httpDate t))) (sat_baseHeadersNow S cx)
        (fun a es h => h) (fun e es h => by obtain ⟨_, t, ht⟩ := h; cases ht))
      (fun base es2 h2 => ?_) (fun e es2 h2 => by obtain ⟨_, t, ht⟩ := h2; cases ht)
    obtain ⟨rfl, t, ht⟩ := h2
    cases ht
    generalize hco : chunkOut req.minor (req.method == b!"HEAD") fr = co
    have hh : HeadOk (cx.http.keepaliveTimeout != 0 && req.keepAlive)
        (relayFields (baseHeaders cx.http.serverTokens (httpDate t)) code hs fr adds
          (keepAfter cx.http.keepaliveTimeout req code (fr.delimited || co)) co)
        (keepAfter cx.http.keepaliveTimeout req code (fr.delimited || co)) :=
      ⟨⟨t, by simp [relayFields, clientFields, baseHeaders]⟩,
        ⟨serverName cx.http.serverTokens, by simp [relayFields, clientFields, baseHeaders]⟩,
        by simp [relayFields, clientFields], keepAfter_canKeep⟩
    have hkeep : ∀ c : Bool, ((fr.delimited || co) && c) = true → (fr.delimited || co) = true := by
      intro c h; simp only [Bool.and_eq_true] at h; exact h.1
    refine Sat.bind (sat_sendHeadOrClose ch sc sni i _) (fun _ es3 h3 => ?_) (fun e es3 h3 => ?_)
    · obtain ⟨-, rfl⟩ := h3.resolve_right (fun h => h.2 () rfl)
      refine Sat.bind (sat_relayBody cx ch hc sc sni i b!"http" none _ rest co) (fun rr es4 h4 => ?_)
        (fun e es4 h4 => absurd rfl (h4.2.2.2 e))
      obtain ⟨hu4, htx4, hcm4, -⟩ := h4
      refine Sat.bind (sat_closeConn (.up i) b!"http" none) (fun _ es5 h5 => ?_)
        (fun e es5 h5 => by cases h5.2)
      obtain ⟨rfl, -⟩ := h5
      refine Sat.pure ⟨E1 ++ ([.send ch (bytesOf (renderHead code (relayFields (baseHeaders cx.http.serverTokens (httpDate t)) code hs fr
          adds (keepAfter cx.http.keepaliveTimeout req code (fr.delimited || co)) co)))] ++ (es4 ++ [.close (.up i)])), by simp, ?_, ?_, ?_⟩
      · refine ⟨noIn_append.mpr ⟨hn1, noIn_append.mpr ⟨sends_noIn (sends_one ch _),
          noIn_append.mpr ⟨upEvs_noIn hc hu4, noIn_up_close hc i⟩⟩⟩, txData ch E1, hi1,
          .inr ⟨code, _, txData ch es4, _, ?_, hh, fun o ho hk => ?_⟩⟩
        · simp [txData_append, txData, bytesOf_toList]
        · cases ho
          exact keepAfter_mono hk (hkeep _)
      · refine ⟨upOnly E1 ++ upOnly es4, ?_, reads_append.mpr ⟨hR1, upOnly_reads_of_upEvs hc hu4⟩⟩
        rw [upOnly_append, upOnly_append, upOnly_append, upOnly_sends hc (sends_one ch _)]
        simp [upOnly, Ev.isUp]
      · refine .inr ⟨E1, es4 ++ [.close (.up i)], hd, pre, sep, rest, code, hs, fr, baseHeaders cx.http.serverTokens (httpDate t),
          keepAfter cx.http.keepaliveTimeout req code (fr.delimited || co), hvd, hrx,
          by simp [hco], .inr ⟨es4, rfl, hu4, by rw [hco]; exact htx4, fun o ho hk => ?_⟩⟩
        cases ho
        obtain ⟨-, -, -, hc4⟩ := (keepAfter_spec _ _ _ _).1.mp hk
        simp only [Bool.and_eq_true] at hc4
        have hrr : rr = (rr.1, true) := by rw [← hc4.2]
        rw [hco]
        exact ⟨hcm4 rr.1 (congrArg _ hrr), hc4.1⟩
    · rcases h3 with ⟨h, -⟩ | ⟨rfl, -⟩
      · cases h
      refine ⟨E1 ++ [.send ch (bytesOf (renderHead code (relayFields (baseHeaders cx.http.serverTokens (httpDate t)) code hs fr
          adds (keepAfter cx.http.keepaliveTimeout req code (fr.delimited || co)) co))), .close (.up i)], by simp, ?_, ?_, ?_⟩
      · refine ⟨noIn_append.mpr ⟨hn1, ?_⟩, txData ch E1, hi1,
          .inr ⟨code, _, [], _, ?_, hh, fun o ho => by cases ho⟩⟩
        · have : [Ev.send ch (bytesOf (renderHead code (relayFields
              (baseHeaders cx.http.serverTokens (httpDate t)) code hs fr adds
              (keepAfter cx.http.keepaliveTimeout req code (fr.delimited || co)) co))), Ev.close (.up i)] =
              [.send ch _] ++ [.close (.up i)] := rfl
          rw [this]
          exact noIn_append.mpr ⟨sends_noIn (sends_one ch _), noIn_up_close hc i⟩
        · simp [txData_append, txData, bytesOf_toList]
      · refine ⟨upOnly E1, ?_, hR1⟩
        rw [upOnly_append]
        simp [upOnly, Ev.isUp, List.filter_cons]
        cases ch with
        | up j => exact absurd rfl (hc j)
        | _ => simp [Ev.isUp]
      · exact .inr ⟨E1, [.close (.up i)], hd, pre, sep, rest, code, hs, fr, baseHeaders cx.http.serverTokens (httpDate t),
          keepAfter cx.http.keepaliveTimeout req code (fr.delimited || co), hvd, hrx,
          by simp [hco], .inl ⟨rfl, fun o h => by cases h⟩⟩

/-- What a proxied request does, for the plan `proxyPlan` chose: the client gets an `Answered`
response; upstream there is nothing (508, 400, `OPTIONS`), or for a forwarded request one
connection attempt: either it failed (and the client got 502), or the request `reqB fields` was
written once, first, and the connection closed last, with only reads in between. -/
def ProxyTrace (ch : Chan) (minor : Nat) (canKeep : Bool) (plan : ProxyPlan) (up : Upstream)
    (reqB : List (Bytes × Bytes) → ByteArray) (r : Except IO.Error Out) (es : List Ev) : Prop :=
  Answered ch minor canKeep (KeepOK r) es ∧ UpShape es ∧
  (∀ fields, plan = .forward fields →
    upOnly es = [.connectFail up] ∨ ∃ i R,
      upOnly es = .connect up i :: .send (.up i) (reqB fields) :: (R ++ [.close (.up i)]) ∧
      Reads (.up i) R) ∧
  ((∀ f, plan ≠ .forward f) → upOnly es = [])

theorem proxyTrace_sends {ch : Chan} (hc : ClientCh ch) {minor : Nat} {canKeep : Bool}
    {plan : ProxyPlan} {up : Upstream} {reqB : List (Bytes × Bytes) → ByteArray}
    {r : Except IO.Error Out} {es : List Ev} (hp : ∀ f, plan ≠ .forward f) (hs : Sends ch es)
    (ha : Answered ch minor canKeep (KeepOK r) es) : ProxyTrace ch minor canKeep plan up reqB r es :=
  ⟨ha, .inl (upOnly_sends hc hs), fun f hf => absurd hf (hp f), fun _ => upOnly_sends hc hs⟩

theorem sat_proxyRequest (cx : Shell.Ctx) (ch : Chan) (hc : ClientCh ch) (sc : Bytes)
    (sni : Option Bytes) (req : Request) (body : ByteArray) (up : Upstream) (target method : Bytes)
    (adds sets : List (Bytes × Bytes)) (vars : Vars) :
    Sat (proxyRequest (mops S) cx (mLink ch sc sni) req body up target method adds sets vars)
      (ProxyTrace ch req.minor (cx.http.keepaliveTimeout != 0 && req.keepAlive)
        (proxyPlan cx.via req.minor method (upstreamHost up) req.headers body.size
          (proxyLookup req.headers vars up) sets) up
        (fun fields => reqBytes method target fields body)) := by
  unfold proxyRequest
  dsimp only
  generalize proxyPlan cx.via req.minor method (upstreamHost up) req.headers body.size
    (proxyLookup req.headers vars up) sets = plan
  cases plan with
  | loop =>
    dsimp only
    refine Sat.bind (sat_warn S _) (fun _ es1 h1 => ?_) (fun e es1 h1 => by cases h1.2)
    obtain ⟨rfl, -⟩ := h1
    exact Sat.mono (sat_sendErrorPage_ch S ch sc sni cx _ 508 req.minor _) (fun r es h =>
      proxyTrace_sends hc (fun f h => by cases h) (by simpa using h.1) (by simpa using h.2.1))
  | badMaxForwards =>
    dsimp only
    exact Sat.mono (sat_sendErrorPage_ch S ch sc sni cx _ 400 req.minor _) (fun r es h =>
      proxyTrace_sends hc (fun f h => by cases h) h.1 h.2.1)
  | options =>
    dsimp only
    exact Sat.mono (sat_sendSimple_ch S ch sc sni cx _ _ 200 _ _ [] req.minor _ keepAfter_canKeep)
      (fun r es h => proxyTrace_sends hc (fun f h => by cases h) h.1 h.2.1)
  | forward fields =>
    dsimp only
    refine Sat.bind (Q1 := fun r es =>
        (∃ i, es = [.connect up i] ∧ r = .ok (some (mLink (.up i) b!"http" none))) ∨
        (es = [.connectFail up] ∧ r = .ok none)) ?_ (fun a es1 h1 => ?_)
      (fun e es1 h1 => by rcases h1 with ⟨_, _, h⟩ | ⟨_, h⟩ <;> cases h)
    · refine Sat.tryCatch (Q1 := fun r es =>
          (∃ i, es = [.connect up i] ∧ r = .ok (some (mLink (.up i) b!"http" none))) ∨
          (es = [.connectFail up] ∧ ∀ l, r ≠ .ok l)) ?_ (fun a es h => ?_) (fun e es h => ?_)
      · refine Sat.bind (sat_connect S up) (fun l es h => ?_) (fun e es h => ?_)
        · rcases h with ⟨i, rfl, h⟩ | ⟨_, hne⟩
          · cases h
            exact Sat.pure (.inl ⟨i, by simp, rfl⟩)
          · exact absurd rfl (hne l)
        · rcases h with ⟨i, _, h⟩ | ⟨rfl, _⟩
          · cases h
          · exact .inr ⟨rfl, fun l h => by cases h⟩
      · rcases h with h | ⟨_, hne⟩
        · exact .inl h
        · exact absurd rfl (hne a)
      · rcases h with ⟨i, _, h⟩ | ⟨rfl, _⟩
        · cases h
        · refine Sat.bind (sat_warn S _) (fun _ es2 h2 => ?_) (fun e es2 h2 => by cases h2.2)
          obtain ⟨rfl, -⟩ := h2
          exact Sat.pure (.inr ⟨by simp, rfl⟩)
    · rcases h1 with ⟨i, rfl, h⟩ | ⟨rfl, h⟩ <;> cases h
      · dsimp only
        refine Sat.mono (sat_proxyOn S cx ch hc sc sni i req body up target method fields adds)
          (fun r es h => ?_)
        obtain ⟨E, rfl, hA, ⟨R, hR, hRr⟩, -⟩ := h
        have hup : upOnly ([Ev.connect up i] ++ Ev.send (.up i) (reqBytes method target fields body) :: E) =
            .connect up i :: .send (.up i) (reqBytes method target fields body) :: (R ++ [.close (.up i)]) := by
          rw [← hR]; simp [upOnly, Ev.isUp, List.filter_cons]
        refine ⟨?_, .inr (.inr ⟨up, i, _, R, hup, hRr⟩), fun f hf => ?_, fun hp => absurd rfl (hp fields)⟩
        · have : [Ev.connect up i] ++ Ev.send (.up i) (reqBytes method target fields body) :: E =
              ([Ev.connect up i] ++ [Ev.send (.up i) (reqBytes method target fields body)]) ++ E := by simp
          rw [this]
          refine answered_prefix (noIn_append.mpr ⟨noIn_connect up i, noIn_up_send i _⟩) ?_ hA
          rw [txData_append]
          simp only [txData, List.append_nil]
          have : (Chan.up i = ch) = False := propext ⟨fun h => hc i h.symm, False.elim⟩
          simp [this]
        · cases hf
          exact .inr ⟨i, R, hup, hRr⟩
      · dsimp only
        refine Sat.mono (sat_sendErrorPage_ch S ch sc sni cx _ 502 req.minor
          (cx.http.keepaliveTimeout != 0 && req.keepAlive)) (fun r es h => ?_)
        have hup : upOnly ([Ev.connectFail up] ++ es) = [.connectFail up] := by
          rw [upOnly_append, upOnly_sends hc h.1]; simp [upOnly, Ev.isUp]
        refine ⟨answered_prefix (noIn_connectFail up) (by simp [txData]) h.2.1,
          .inr (.inl ⟨up, hup⟩), fun f hf => .inl hup, fun hp => absurd rfl (hp fields)⟩

end LeanNginx.Spec
