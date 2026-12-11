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

/-- **The relay sends exactly what `RelaySt.feed` decides.** Whatever happens (the upstream
closes, times out, fails, or a write to the client fails), the bytes written to the client are
`RelaySt.run` over the first piece and the data pieces read from the upstream, and the relay
reports a complete body only when that run ends `finished`. -/
theorem sat_relayLoop (ch : Chan) (hc : ClientCh ch) (sc : Bytes) (sni : Option Bytes) (i : Nat)
    (sc' : Bytes) (sni' : Option Bytes) :
    ∀ fuel st piece acc, Sat (relayLoop (mLink (.up i) sc' sni') (mLink ch sc sni) fuel st piece acc)
      (fun r es => UpEvs i ch es ∧
        txData ch es = (RelaySt.run st (piece :: rxPieces (.up i) es)).2 ∧
        ∀ n, r = .ok (n, true) → (RelaySt.run st (piece :: rxPieces (.up i) es)).1.complete = true) := by
  intro fuel
  induction fuel with
  | zero =>
    intro st piece acc
    unfold relayLoop
    split
    · rename_i hw
      have hw' : st.waiting = false := by simpa using hw
      exact Sat.pure ⟨upEvs_nil _ _, by simp [RelaySt.run, hw', txData, rxPieces],
        fun n h => by
          simp only [Except.ok.injEq, Prod.mk.injEq] at h
          simp [RelaySt.run, hw', rxPieces, h.2]⟩
    · rename_i hw
      have hw' : st.waiting = true := by simpa using hw
      refine Sat.bind (sat_sendRelayOut ch sc sni piece _) (fun n es1 h1 => ?_)
        (fun e es1 h1 => ⟨upEvs_sends h1.1, ?_, fun _ h => by cases h⟩)
      · have hp := rxPieces_sends (i := i) hc h1.1
        split
        · rename_i hw2
          refine Sat.pure ⟨by simpa using upEvs_sends h1.1, ?_, fun m h => ?_⟩
          · simp [rxPieces_append, hp, relay_run_waiting hw', h1.2, RelaySt.run, rxPieces, hw']
          · simp only [Except.ok.injEq, Prod.mk.injEq] at h
            simp [rxPieces_append, hp, relay_run_waiting hw', RelaySt.run, rxPieces, hw', h.2]
        · exact Sat.pure ⟨by simpa using upEvs_sends h1.1,
            by simp [rxPieces_append, hp, relay_run_waiting hw', h1.2, RelaySt.run, rxPieces, hw'],
            fun m h => by simp at h⟩
      · rw [rxPieces_sends hc h1.1, relay_run_waiting hw', h1.2]; simp [RelaySt.run, hw']
  | succ k ih =>
    intro st piece acc
    unfold relayLoop
    split
    · rename_i hw
      have hw' : st.waiting = false := by simpa using hw
      exact Sat.pure ⟨upEvs_nil _ _, by simp [RelaySt.run, hw', txData, rxPieces],
        fun n h => by
          simp only [Except.ok.injEq, Prod.mk.injEq] at h
          simp [RelaySt.run, hw', rxPieces, h.2]⟩
    · rename_i hw
      have hw' : st.waiting = true := by simpa using hw
      refine Sat.bind (sat_sendRelayOut ch sc sni piece _) (fun n es1 h1 => ?_)
        (fun e es1 h1 => ⟨upEvs_sends h1.1, ?_, fun _ h => by cases h⟩)
      · have hp := rxPieces_sends (i := i) hc h1.1
        split
        · rename_i hw2
          refine Sat.pure ⟨by simpa using upEvs_sends h1.1, ?_, fun m h => ?_⟩
          · simp [rxPieces_append, hp, relay_run_waiting hw', h1.2, RelaySt.run, rxPieces, hw']
          · simp only [Except.ok.injEq, Prod.mk.injEq] at h
            simp [rxPieces_append, hp, relay_run_waiting hw', RelaySt.run, rxPieces, hw', h.2]
        · refine Sat.bind (sat_recv (.up i) sc' sni' _) (fun x es2 h2 => ?_) (fun e es2 h2 => ?_)
          · obtain ⟨rx, rfl, hrx⟩ := h2
            split
            · rename_i d
              have hrxd : rx = .data d := by cases rx <;> simp_all [Rx.result]
              subst hrxd
              refine Sat.mono (ih _ d _) (fun r es3 h3 => ⟨?_, ?_, fun m hm => ?_⟩)
              · exact upEvs_append.mpr ⟨upEvs_sends h1.1,
                  upEvs_append.mpr ⟨fun e he => .inl ⟨_, by simpa using he⟩, h3.1⟩⟩
              · simp only [txData_append, rxPieces_append, hp, h1.2, List.nil_append,
                  relay_run_waiting hw']
                simp [txData, rxPieces, h3.2.1]
              · have := h3.2.2 m hm
                simp only [rxPieces_append, hp, List.nil_append, relay_run_waiting hw']
                simpa [rxPieces] using this
            · exact Sat.pure ⟨upEvs_append.mpr ⟨upEvs_sends h1.1,
                  by simpa using upEvs_reads (ch := ch) (reads_one (.up i) rx)⟩,
                by
                  have hrp : rxPieces (.up i) [.recv (.up i) rx] = [] := by
                    cases rx <;> simp_all [rxPieces, Rx.result]
                  simp [txData_append, rxPieces_append, hp, hrp, h1.2, relay_run_waiting hw',
                    RelaySt.run, txData, hw'],
                fun m h => by cases h⟩
          · obtain ⟨rx, rfl, hrx⟩ := h2
            have hrp : rxPieces (.up i) [.recv (.up i) rx] = [] := by
              cases rx <;> simp_all [rxPieces, Rx.result]
            exact ⟨upEvs_append.mpr ⟨upEvs_sends h1.1, fun e he => .inl ⟨rx, by simpa using he⟩⟩,
              by simp [txData_append, rxPieces_append, hp, hrp, h1.2, relay_run_waiting hw',
                RelaySt.run, txData, hw'],
              fun _ h => by cases h⟩
      · rw [rxPieces_sends hc h1.1, relay_run_waiting hw', h1.2]; simp [RelaySt.run, hw']

theorem sat_relayBody (cx : Shell.Ctx) (ch : Chan) (hc : ClientCh ch) (sc : Bytes)
    (sni : Option Bytes) (i : Nat) (sc' : Bytes) (sni' : Option Bytes) (mode : RelayMode)
    (rest : ByteArray) :
    Sat (relayBody cx (mLink (.up i) sc' sni') (mLink ch sc sni) mode rest)
      (fun r es => UpEvs i ch es ∧
        txData ch es = (RelaySt.run (RelaySt.start mode) (rest :: rxPieces (.up i) es)).2 ∧
        (∀ n, r = .ok (n, true) →
          (RelaySt.run (RelaySt.start mode) (rest :: rxPieces (.up i) es)).1.complete = true) ∧
        ∀ x, r ≠ .error x) := by
  unfold relayBody
  exact Sat.tryCatch (sat_relayLoop ch hc sc sni i sc' sni' _ _ _ _)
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
bytes read, followed by exactly what `RelaySt.run` gives for the bytes after that head (unless
writing the head failed). -/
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
        E = A ++ .send ch (bytesOf (renderHead code (clientFields base code hs fr adds keep))) :: B ∧
        ((B = [.close (.up i)] ∧ ∀ o, r ≠ .ok o) ∨
         ∃ B', B = B' ++ [.close (.up i)] ∧ UpEvs i ch B' ∧
           txData ch B' = (RelaySt.run (RelaySt.start (relayMode head fr))
             (rest :: rxPieces (.up i) B')).2))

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
    have hk0 := keepAfter_canKeep (ka := cx.http.keepaliveTimeout) (req := req) (code := code)
      (c := fr.delimited)
    have hh : HeadOk (cx.http.keepaliveTimeout != 0 && req.keepAlive)
        (clientFields (baseHeaders cx.http.serverTokens (httpDate t)) code hs fr adds
          (keepAfter cx.http.keepaliveTimeout req code fr.delimited))
        (keepAfter cx.http.keepaliveTimeout req code fr.delimited) :=
      ⟨⟨t, by simp [clientFields, baseHeaders]⟩,
        ⟨serverName cx.http.serverTokens, by simp [clientFields, baseHeaders]⟩,
        by simp [clientFields], keepAfter_canKeep⟩
    have hkeep : ∀ c : Bool, (fr.delimited && c) = true → fr.delimited = true := by
      intro c h; simp at h; exact h.1
    refine Sat.bind (sat_sendHeadOrClose ch sc sni i _) (fun _ es3 h3 => ?_) (fun e es3 h3 => ?_)
    · obtain ⟨-, rfl⟩ := h3.resolve_right (fun h => h.2 () rfl)
      refine Sat.bind (sat_relayBody cx ch hc sc sni i b!"http" none _ rest) (fun rr es4 h4 => ?_)
        (fun e es4 h4 => absurd rfl (h4.2.2.2 e))
      obtain ⟨hu4, htx4, -, -⟩ := h4
      refine Sat.bind (sat_closeConn (.up i) b!"http" none) (fun _ es5 h5 => ?_)
        (fun e es5 h5 => by cases h5.2)
      obtain ⟨rfl, -⟩ := h5
      refine Sat.pure ⟨E1 ++ ([.send ch (bytesOf (renderHead code (clientFields (baseHeaders cx.http.serverTokens (httpDate t)) code hs fr
          adds (keepAfter cx.http.keepaliveTimeout req code fr.delimited))))] ++ (es4 ++ [.close (.up i)])), by simp, ?_, ?_, ?_⟩
      · refine ⟨noIn_append.mpr ⟨hn1, noIn_append.mpr ⟨sends_noIn (sends_one ch _),
          noIn_append.mpr ⟨upEvs_noIn hc hu4, noIn_up_close hc i⟩⟩⟩, txData ch E1, hi1,
          .inr ⟨code, _, txData ch es4, _, ?_, hh, fun o ho hk => ?_⟩⟩
        · simp [txData_append, txData, bytesOf_toList]
        · cases ho
          exact keepAfter_mono hk (hkeep _)
      · refine ⟨upOnly E1 ++ upOnly es4, ?_, reads_append.mpr ⟨hR1, upOnly_reads_of_upEvs hc hu4⟩⟩
        rw [upOnly_append, upOnly_append, upOnly_append, upOnly_sends hc (sends_one ch _)]
        simp [upOnly, Ev.isUp]
      · exact .inr ⟨E1, es4 ++ [.close (.up i)], hd, pre, sep, rest, code, hs, fr, baseHeaders cx.http.serverTokens (httpDate t),
          keepAfter cx.http.keepaliveTimeout req code fr.delimited, hvd, hrx,
          by simp, .inr ⟨es4, rfl, hu4, htx4⟩⟩
    · rcases h3 with ⟨h, -⟩ | ⟨rfl, -⟩
      · cases h
      refine ⟨E1 ++ [.send ch (bytesOf (renderHead code (clientFields (baseHeaders cx.http.serverTokens (httpDate t)) code hs fr
          adds (keepAfter cx.http.keepaliveTimeout req code fr.delimited)))), .close (.up i)], by simp, ?_, ?_, ?_⟩
      · refine ⟨noIn_append.mpr ⟨hn1, ?_⟩, txData ch E1, hi1,
          .inr ⟨code, _, [], _, ?_, hh, fun o ho => by cases ho⟩⟩
        · have : [Ev.send ch (bytesOf (renderHead code (clientFields
              (baseHeaders cx.http.serverTokens (httpDate t)) code hs fr adds
              (keepAfter cx.http.keepaliveTimeout req code fr.delimited)))), Ev.close (.up i)] =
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
          keepAfter cx.http.keepaliveTimeout req code fr.delimited, hvd, hrx,
          by simp, .inl ⟨rfl, fun o h => by cases h⟩⟩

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
