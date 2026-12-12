import LeanNginx.SpecServe
import LeanNginx.SpecConfig
import LeanNginx.ProxyManners
/-!
# Specification of the proxy's manners: loops, `Via`, `Max-Forwards`, 1xx, `proxy_set_header`

The decisions of `LeanNginx/ProxyManners.lean` (`proxyPlan`, `proxyFields`, `interimWire`), the
`TRACE` refusal in `route` and the self-proxy check of `nginx -t` (`checkSelfProxy`), stated for
all inputs. Requirements R35 and R36 cite these theorems. Same rules as `Spec.lean`: every theorem
has a docstring, vectors are kernel-checked, `./audit.sh` checks the axioms.
-/

set_option linter.unusedSimpArgs false

namespace LeanNginx.Spec
open LeanNginx LeanNginx.Proofs

/-! ## Byte-list helpers -/

theorem splitOnByte_single (sep : UInt8) : ∀ b : Bytes, sep ∉ b → splitOnByte sep b = [b]
  | [], _ => rfl
  | c :: rest, h => by
    have hc : c ≠ sep := fun e => h (e ▸ List.mem_cons_self)
    have hr : sep ∉ rest := fun m => h (List.mem_cons_of_mem _ m)
    simp [splitOnByte, hc, splitOnByte_single sep rest hr]

theorem splitOnByte_append_sep (sep : UInt8) (b : Bytes) : ∀ a : Bytes, sep ∉ a →
    splitOnByte sep (a ++ sep :: b) = a :: splitOnByte sep b
  | [], _ => by simp [splitOnByte]
  | c :: a, h => by
    have hc : c ≠ sep := fun e => h (e ▸ List.mem_cons_self)
    have ha : sep ∉ a := fun m => h (List.mem_cons_of_mem _ m)
    simp [splitOnByte, hc, splitOnByte_append_sep sep b a ha]

theorem map_tab_id : ∀ l : Bytes, (∀ c ∈ l, c ≠ 9) → l.map (fun c => if c == 9 then 32 else c) = l
  | [], _ => rfl
  | c :: l, h => by
    have hc : c ≠ 9 := h c List.mem_cons_self
    rw [List.map_cons, map_tab_id l (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    simp [hc]

theorem viaPrefix_bytes (minor : Nat) : ∀ c ∈ b!"1." ++ decDigits minor, isDigit c = true ∨ c = 46 := by
  intro c hc
  rcases List.mem_append.mp hc with h | h
  · simp at h; rcases h with rfl | rfl <;> decide
  · rcases decDigits_go_digits _ minor [] c h with h | h
    · simp at h
    · exact Or.inl h

theorem token_byte (p : Bytes) (hp : isToken p = true) : ∀ c ∈ p, isTChar c = true := by
  intro c hc
  simp only [isToken, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    List.all_eq_true] at hp
  exact hp.2 c hc

/-- **This server's `Via` entry is recognised wherever it appears.** For a pseudonym that is a
token (so without space, tab or comma), any field list with a `Via` field carrying
`viaValue minor pseudo` is one `viaHas pseudo` flags. -/
theorem viaHas_of_mem (pseudo : Bytes) (minor : Nat) (hp : isToken pseudo = true)
    (hs : List (Bytes × Bytes)) (n : Bytes) (hn : wireName n = b!"via")
    (hmem : (n, viaValue minor pseudo) ∈ hs) : viaHas pseudo hs = true := by
  have hpt := token_byte pseudo hp
  have hne : pseudo ≠ [] := by
    intro e; subst e; simp [isToken] at hp
  have hpre := viaPrefix_bytes minor
  have hdig : ∀ x : UInt8, isDigit x = true → x ≠ 32 ∧ x ≠ 44 ∧ x ≠ 9 := by
    intro x hx; refine ⟨?_, ?_, ?_⟩ <;> (rintro rfl; revert hx; decide)
  have htc : ∀ x : UInt8, isTChar x = true → x ≠ 32 ∧ x ≠ 44 ∧ x ≠ 9 := by
    intro x hx; refine ⟨?_, ?_, ?_⟩ <;> (rintro rfl; revert hx; decide)
  have hbyte : ∀ c ∈ viaValue minor pseudo, c ≠ 44 ∧ c ≠ 9 := by
    intro c hc
    simp only [viaValue, List.mem_append, List.mem_singleton] at hc
    rcases hc with ((h | h) | h) | h
    · rcases hpre c (List.mem_append_left _ h) with h' | rfl
      · exact ⟨(hdig c h').2.1, (hdig c h').2.2⟩
      · decide
    · rcases hpre c (List.mem_append_right _ h) with h' | rfl
      · exact ⟨(hdig c h').2.1, (hdig c h').2.2⟩
      · decide
    · subst h; decide
    · exact ⟨(htc c (hpt c h)).2.1, (htc c (hpt c h)).2.2⟩
  have hsplit : splitOnByte 44 (viaValue minor pseudo) = [viaValue minor pseudo] :=
    splitOnByte_single 44 _ (fun m => (hbyte 44 m).1 rfl)
  have hmap := map_tab_id (viaValue minor pseudo) (fun c hc => (hbyte c hc).2)
  have hshape : viaValue minor pseudo = (b!"1." ++ decDigits minor) ++ 32 :: pseudo := by
    simp [viaValue, List.append_assoc]
  have h32 : (32 : UInt8) ∉ b!"1." ++ decDigits minor := by
    intro m
    rcases hpre 32 m with h | h
    · exact (hdig 32 h).1 rfl
    · cases h
  have h32p : (32 : UInt8) ∉ pseudo := fun m => (htc 32 (hpt 32 m)).1 rfl
  have hwords : pseudo ∈ viaWords (viaValue minor pseudo) := by
    unfold viaWords
    rw [hmap, hshape, splitOnByte_append_sep 32 _ _ h32, splitOnByte_single 32 _ h32p]
    simp [hne]
  unfold viaHas
  rw [List.any_eq_true]
  refine ⟨(n, viaValue minor pseudo), List.mem_filter.mpr ⟨hmem, by simp [hn]⟩, ?_⟩
  rw [hsplit]
  simp only [List.any_cons, List.any_nil, Bool.or_false]
  exact List.elem_iff.mpr hwords

/-! ## `proxy_set_header` entries (`usableSets`) -/

theorem dedupSets_sub : ∀ (seen : List Bytes) (l : List (Bytes × Bytes)), ∀ e ∈ dedupSets seen l, e ∈ l
  | _, [], e, he => by simp [dedupSets] at he
  | seen, x :: xs, e, he => by
    unfold dedupSets at he
    split at he
    · exact List.mem_cons_of_mem _ (dedupSets_sub seen xs e he)
    · rcases List.mem_cons.mp he with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (dedupSets_sub _ xs e h)

theorem dedupSets_nodup : ∀ (seen : List Bytes) (l : List (Bytes × Bytes)),
    ((dedupSets seen l).map fun e => wireName e.1).Nodup ∧
      ∀ e ∈ dedupSets seen l, wireName e.1 ∉ seen
  | _, [] => by simp [dedupSets]
  | seen, x :: xs => by
    unfold dedupSets
    split
    · exact dedupSets_nodup seen xs
    · rename_i hx
      obtain ⟨ih1, ih2⟩ := dedupSets_nodup (wireName x.1 :: seen) xs
      refine ⟨?_, ?_⟩
      · rw [List.map_cons, List.nodup_cons]
        refine ⟨?_, ih1⟩
        intro hm
        obtain ⟨e, he, hw⟩ := List.mem_map.mp hm
        exact ih2 e he (by rw [hw]; exact List.mem_cons_self)
      · intro e he
        rcases List.mem_cons.mp he with rfl | h
        · simpa using hx
        · exact fun hs => ih2 e h (List.mem_cons_of_mem _ hs)

/-- **No `proxy_set_header` entry that takes effect names a field the proxy owns**
(`proxySetRefused`: framing, connection, `Via`, `Max-Forwards`), whatever the configuration. -/
theorem usableSets_not_refused (look : Bytes → Option Bytes) (sets : List (Bytes × Bytes)) :
    ∀ e ∈ usableSets look sets, wireName e.1 ∉ proxySetRefused := by
  intro e he
  simp only [usableSets, List.mem_map] at he
  obtain ⟨e0, he0, rfl⟩ := he
  have := (List.mem_filter.mp (dedupSets_sub [] _ e0 he0)).2
  simpa using this

/-- **At most one effective entry per field name.** -/
theorem usableSets_nodup (look : Bytes → Option Bytes) (sets : List (Bytes × Bytes)) :
    ((usableSets look sets).map fun e => wireName e.1).Nodup := by
  simp only [usableSets, List.map_map]
  exact (dedupSets_nodup [] _).1

theorem filter_find_nodup {α : Type} (f : α → Bytes) (n : Bytes) :
    ∀ (es : List α) (e0 : α), (es.map f).Nodup → es.find? (fun e => f e == n) = some e0 →
      es.filter (fun e => f e == n) = [e0]
  | [], _, _, h => by simp at h
  | x :: xs, e0, hnd, h => by
    rw [List.map_cons, List.nodup_cons] at hnd
    by_cases hx : f x = n
    · simp only [List.find?_cons, hx, beq_self_eq_true, Option.some.injEq] at h
      subst h
      have : xs.filter (fun e => f e == n) = [] := by
        rw [List.filter_eq_nil_iff]
        intro y hy hyn
        simp only [beq_iff_eq] at hyn
        exact hnd.1 (List.mem_map.mpr ⟨y, hy, hyn.trans hx.symm⟩)
      simp [List.filter_cons, hx, this]
    · have hx' : (f x == n) = false := by simpa using hx
      simp only [List.find?_cons, hx'] at h
      simp only [List.filter_cons, hx', Bool.false_eq_true, ↓reduceIte]
      exact filter_find_nodup f n xs e0 hnd.2 h

theorem find_mem_of_setValue (look : Bytes → Option Bytes) (sets : List (Bytes × Bytes)) (n v : Bytes)
    (h : setValue look sets n = some v) :
    ∃ e0, (usableSets look sets).find? (fun e => wireName e.1 == n) = some e0 ∧ e0.2 = v ∧
      wireName e0.1 = n ∧ e0 ∈ usableSets look sets := by
  unfold setValue at h
  cases hf : (usableSets look sets).find? (fun e => wireName e.1 == n) with
  | none => simp [hf] at h
  | some e0 =>
    simp only [hf, Option.map_some, Option.some.injEq] at h
    have hm := List.mem_of_find?_eq_some hf
    have hp := List.find?_some hf
    simp only [beq_iff_eq] at hp
    exact ⟨e0, rfl, h, hp, hm⟩

/-- **A field `proxy_set_header` sets is never one the proxy owns.** -/
theorem setValue_not_refused (look : Bytes → Option Bytes) (sets : List (Bytes × Bytes)) (n v : Bytes)
    (h : setValue look sets n = some v) : n ∉ proxySetRefused := by
  obtain ⟨e0, _, _, hn, hm⟩ := find_mem_of_setValue look sets n v h
  rw [← hn]; exact usableSets_not_refused look sets e0 hm

/-! ## The fields sent upstream (`proxyFields`) -/

theorem filter_keep_of {α : Type} (keep q : α → Bool) (l : List α) (h : ∀ x, q x = true → keep x = true) :
    (l.filter keep).filter q = l.filter q := by
  rw [List.filter_filter]
  apply List.filter_congr
  intro x _
  cases hq : q x <;> simp [hq, h x]

theorem refused_conn : b!"connection" ∈ proxySetRefused := by decide
theorem refused_cl : b!"content-length" ∈ proxySetRefused := by decide
theorem refused_via : b!"via" ∈ proxySetRefused := by decide
theorem refused_mf : b!"max-forwards" ∈ proxySetRefused := by decide
theorem hop_sub : ∀ x ∈ hopByHop, x = b!"host" ∨ x ∈ proxySetRefused := by decide

theorem wn_host : wireName b!"Host" = b!"host" := by decide
theorem wn_conn : wireName b!"Connection" = b!"connection" := by decide
theorem wn_cl : wireName b!"Content-Length" = b!"content-length" := by decide
theorem wn_via : wireName b!"Via" = b!"via" := by decide
theorem wn_mf : wireName b!"Max-Forwards" = b!"max-forwards" := by decide

/-- The client fields `proxyFields` passes on to `upstreamFields`. -/
def keptClient (es : List (Bytes × Bytes)) (mf : Option Nat) (hs : List (Bytes × Bytes)) :
    List (Bytes × Bytes) :=
  hs.filter fun f => !(es.map fun e => wireName e.1).contains (wireName f.1) &&
    !(mf.isSome && wireName f.1 == b!"max-forwards")

theorem proxyFields_eq (pseudo : Bytes) (minor : Nat) (method host : Bytes) (hs : List (Bytes × Bytes))
    (bodyLen : Nat) (es : List (Bytes × Bytes)) (mf : Option Nat) :
    proxyFields pseudo minor method host hs bodyLen es mf =
      upstreamFields (setHost es host) method (keptClient es mf hs) bodyLen ++
      es.filter (fun e => wireName e.1 != b!"host" && !e.2.isEmpty) ++
      mfFields mf ++
      [(b!"Via", viaValue minor pseudo)] := rfl

/-- A field name that no effective entry uses and that is not `max-forwards` keeps all client
fields of that name. -/
theorem keptClient_keep (es : List (Bytes × Bytes)) (mf : Option Nat) (f : Bytes × Bytes)
    (hes : ∀ e ∈ es, wireName e.1 ∉ proxySetRefused) (hr : wireName f.1 ∈ proxySetRefused)
    (hmf : wireName f.1 ≠ b!"max-forwards") :
    (!(es.map fun e => wireName e.1).contains (wireName f.1) &&
      !(mf.isSome && wireName f.1 == b!"max-forwards")) = true := by
  have h1 : (es.map fun e => wireName e.1).contains (wireName f.1) = false := by
    cases hc : (es.map fun e => wireName e.1).contains (wireName f.1)
    · rfl
    · obtain ⟨e, he, hw⟩ := List.mem_map.mp (List.contains_iff_mem.mp hc)
      exact absurd (hw ▸ hr) (hes e he)
  rw [h1]
  simp [hmf]

theorem connTokens_kept (es : List (Bytes × Bytes)) (mf : Option Nat) (hs : List (Bytes × Bytes))
    (hes : ∀ e ∈ es, wireName e.1 ∉ proxySetRefused) :
    connTokens (keptClient es mf hs) = connTokens hs := by
  unfold connTokens keptClient
  rw [filter_keep_of]
  intro f hf
  simp only [beq_iff_eq] at hf
  exact keptClient_keep es mf f hes (hf ▸ refused_conn) (by rw [hf]; decide)

/-- **The client's own `Via` fields are forwarded as `forwardable` would**, whatever
`proxy_set_header` and `Max-Forwards` remove. -/
theorem forwardable_kept_via (es : List (Bytes × Bytes)) (mf : Option Nat) (hs : List (Bytes × Bytes))
    (hes : ∀ e ∈ es, wireName e.1 ∉ proxySetRefused) :
    (forwardable (keptClient es mf hs)).filter (fun f => wireName f.1 == b!"via") =
      (forwardable hs).filter (fun f => wireName f.1 == b!"via") := by
  unfold forwardable
  rw [connTokens_kept es mf hs hes, List.filter_filter, List.filter_filter]
  unfold keptClient
  rw [filter_keep_of]
  intro f hf
  simp only [Bool.and_eq_true, beq_iff_eq] at hf
  exact keptClient_keep es mf f hes (hf.1 ▸ refused_via) (by rw [hf.1]; decide)

/-- Filtering `proxyFields` by a name: the four parts. -/
theorem proxyFields_filter (pseudo : Bytes) (minor : Nat) (method host : Bytes)
    (hs : List (Bytes × Bytes)) (bodyLen : Nat) (es : List (Bytes × Bytes)) (mf : Option Nat) (n : Bytes)
    (hh : n ≠ b!"host") (hc : n ≠ b!"connection") (hl : n ≠ b!"content-length") (hv : n ≠ b!"via") :
    (proxyFields pseudo minor method host hs bodyLen es mf).filter (fun f => wireName f.1 == n) =
      (forwardable (keptClient es mf hs)).filter (fun f => wireName f.1 == n) ++
      (es.filter (fun e => wireName e.1 != b!"host" && !e.2.isEmpty)).filter (fun f => wireName f.1 == n) ++
      (mfFields mf).filter
        (fun f => wireName f.1 == n) := by
  rw [proxyFields_eq]
  simp only [upstreamFields, List.filter_append]
  have hV : [(b!"Via", viaValue minor pseudo)].filter (fun f => wireName f.1 == n) = [] := by
    simp [wn_via, Ne.symm hv]
  have hfix : ([(b!"Host", setHost es host), (b!"Connection", b!"close")] : List (Bytes × Bytes)).filter
      (fun f => wireName f.1 == n) = [] := by
    simp [List.filter_cons, wn_host, wn_conn, Ne.symm hh, Ne.symm hc]
  have hcl : ((if bodyLen > 0 || needsLength method then [(b!"Content-Length", decDigits bodyLen)] else []) :
      List (Bytes × Bytes)).filter (fun f => wireName f.1 == n) = [] := by
    split <;> simp [wn_cl, Ne.symm hl]
  rw [hV, hfix, hcl]
  simp

/-! ## `proxyPlan` -/

/-- **What a forwarded request is.** When `proxyPlan` forwards, the request's `Via` does not name
this server, and the fields are `proxyFields` with the effective `proxy_set_header` entries and
either no `Max-Forwards` of the proxy's own, or (an `OPTIONS` with `Max-Forwards: n+1`) `n`. -/
theorem proxyPlan_forward (pseudo : Bytes) (minor : Nat) (method host : Bytes)
    (hs : List (Bytes × Bytes)) (bodyLen : Nat) (look : Bytes → Option Bytes)
    (sets fs : List (Bytes × Bytes))
    (h : proxyPlan pseudo minor method host hs bodyLen look sets = .forward fs) :
    viaHas pseudo hs = false ∧ ∃ mf,
      fs = proxyFields pseudo minor method host hs bodyLen (usableSets look sets) mf ∧
      (mf = none ∨ ∃ n, method = b!"OPTIONS" ∧ maxForwards hs = .val (n + 1) ∧ mf = some n) := by
  unfold proxyPlan at h
  simp only at h
  split at h
  · cases h
  · rename_i hv
    refine ⟨by simpa using hv, ?_⟩
    split at h
    · rename_i hm
      split at h
      · cases h; exact ⟨none, rfl, .inl rfl⟩
      · cases h
      · cases h
      · rename_i n hmf
        cases h
        exact ⟨some n, rfl, .inr ⟨n, by simpa using hm, hmf, rfl⟩⟩
    · cases h; exact ⟨none, rfl, .inl rfl⟩

/-- **R35 (loop): a request that names this server in `Via` is never forwarded.** -/
theorem proxyPlan_loop (pseudo : Bytes) (minor : Nat) (method host : Bytes)
    (hs : List (Bytes × Bytes)) (bodyLen : Nat) (look : Bytes → Option Bytes)
    (sets : List (Bytes × Bytes)) (h : viaHas pseudo hs = true) :
    proxyPlan pseudo minor method host hs bodyLen look sets = .loop := by
  simp [proxyPlan, h]

/-- **R35 (Via): the request sent upstream carries the client's own `Via` fields, then exactly one
more: this server's entry** (received-protocol `1.minor`, the pseudonym), RFC 9110 §7.6.3. -/
theorem proxyPlan_via (pseudo : Bytes) (minor : Nat) (method host : Bytes)
    (hs : List (Bytes × Bytes)) (bodyLen : Nat) (look : Bytes → Option Bytes)
    (sets fs : List (Bytes × Bytes))
    (h : proxyPlan pseudo minor method host hs bodyLen look sets = .forward fs) :
    fs.filter (fun f => wireName f.1 == b!"via") =
      (forwardable hs).filter (fun f => wireName f.1 == b!"via") ++ [(b!"Via", viaValue minor pseudo)] := by
  obtain ⟨_, mf, rfl, _⟩ := proxyPlan_forward pseudo minor method host hs bodyLen look sets fs h
  have hes := usableSets_not_refused look sets
  rw [proxyFields_eq]
  simp only [upstreamFields, List.filter_append]
  have hX : ((usableSets look sets).filter (fun e => wireName e.1 != b!"host" && !e.2.isEmpty)).filter
      (fun f => wireName f.1 == b!"via") = [] := by
    rw [List.filter_eq_nil_iff]
    intro e he hev
    have := hes e (List.mem_filter.mp he).1
    simp only [beq_iff_eq] at hev
    exact this (hev ▸ refused_via)
  have hM : (mfFields mf).filter (fun f => wireName f.1 == b!"via") = [] := by
    cases mf <;> simp [mfFields, wn_mf]
  have hfix : ([(b!"Host", setHost (usableSets look sets) host), (b!"Connection", b!"close")] :
      List (Bytes × Bytes)).filter (fun f => wireName f.1 == b!"via") = [] := by
    simp [List.filter_cons, wn_host, wn_conn]
  have hcl : ((if bodyLen > 0 || needsLength method then [(b!"Content-Length", decDigits bodyLen)] else []) :
      List (Bytes × Bytes)).filter (fun f => wireName f.1 == b!"via") = [] := by
    split <;> simp [wn_cl]
  rw [hX, hM, hfix, hcl, forwardable_kept_via _ mf hs hes]
  simp [wn_via]

/-- **R35 (Max-Forwards: 0): an `OPTIONS` with `Max-Forwards: 0` is answered here**, not
forwarded (RFC 9110 §7.6.2), unless it is a loop. -/
theorem proxyPlan_options_zero (pseudo : Bytes) (minor : Nat) (host : Bytes)
    (hs : List (Bytes × Bytes)) (bodyLen : Nat) (look : Bytes → Option Bytes)
    (sets : List (Bytes × Bytes)) (hv : viaHas pseudo hs = false) (hm : maxForwards hs = .val 0) :
    proxyPlan pseudo minor b!"OPTIONS" host hs bodyLen look sets = .options := by
  simp [proxyPlan, hv, hm]

/-- **R35 (Max-Forwards: n+1): an `OPTIONS` is forwarded with exactly one `Max-Forwards`, the
received value minus one** (RFC 9110 §7.6.2). -/
theorem proxyPlan_options_dec (pseudo : Bytes) (minor : Nat) (host : Bytes)
    (hs : List (Bytes × Bytes)) (bodyLen : Nat) (look : Bytes → Option Bytes)
    (sets : List (Bytes × Bytes)) (n : Nat) (hv : viaHas pseudo hs = false)
    (hm : maxForwards hs = .val (n + 1)) :
    ∃ fs, proxyPlan pseudo minor b!"OPTIONS" host hs bodyLen look sets = .forward fs ∧
      fs.filter (fun f => wireName f.1 == b!"max-forwards") = [(b!"Max-Forwards", decDigits n)] := by
  refine ⟨proxyFields pseudo minor b!"OPTIONS" host hs bodyLen (usableSets look sets) (some n),
    by simp [proxyPlan, hv, hm], ?_⟩
  have hes := usableSets_not_refused look sets
  rw [proxyFields_filter _ _ _ _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide)]
  have hF : (forwardable (keptClient (usableSets look sets) (some n) hs)).filter
      (fun f => wireName f.1 == b!"max-forwards") = [] := by
    rw [List.filter_eq_nil_iff]
    intro f hf hfn
    have hk := (forwardable_spec _ f hf).1
    simp only [keptClient, List.mem_filter] at hk
    simp only [beq_iff_eq] at hfn
    simp [hfn] at hk
  have hX : ((usableSets look sets).filter (fun e => wireName e.1 != b!"host" && !e.2.isEmpty)).filter
      (fun f => wireName f.1 == b!"max-forwards") = [] := by
    rw [List.filter_eq_nil_iff]
    intro e he hev
    have := hes e (List.mem_filter.mp he).1
    simp only [beq_iff_eq] at hev
    exact this (hev ▸ refused_mf)
  rw [hF, hX]
  simp [mfFields, wn_mf]

/-- **R35 (Max-Forwards invalid): an `OPTIONS` with an invalid or repeated `Max-Forwards` is
refused (400), not forwarded.** -/
theorem proxyPlan_options_bad (pseudo : Bytes) (minor : Nat) (host : Bytes)
    (hs : List (Bytes × Bytes)) (bodyLen : Nat) (look : Bytes → Option Bytes)
    (sets : List (Bytes × Bytes)) (hv : viaHas pseudo hs = false) (hm : maxForwards hs = .bad) :
    proxyPlan pseudo minor b!"OPTIONS" host hs bodyLen look sets = .badMaxForwards := by
  simp [proxyPlan, hv, hm]

/-- **Only `OPTIONS` is answered here or refused for its `Max-Forwards`**: any other method is
forwarded or, for a loop, answered 508. -/
theorem proxyPlan_other (pseudo : Bytes) (minor : Nat) (method host : Bytes)
    (hs : List (Bytes × Bytes)) (bodyLen : Nat) (look : Bytes → Option Bytes)
    (sets : List (Bytes × Bytes)) (hm : method ≠ b!"OPTIONS") :
    proxyPlan pseudo minor method host hs bodyLen look sets = .loop ∨
      ∃ fs, proxyPlan pseudo minor method host hs bodyLen look sets = .forward fs := by
  unfold proxyPlan
  simp only
  split
  · exact .inl rfl
  · have : (method == b!"OPTIONS") = false := by simpa using hm
    simp [this]

/-- **R36 (a): a field `proxy_set_header` sets to an empty value never reaches the upstream**
(other than `Host`, which falls back to the upstream's own): not the client's, not the
configuration's. This is the sanitizing use, e.g. `proxy_set_header Authorization "";`. -/
theorem proxyPlan_set_empty (pseudo : Bytes) (minor : Nat) (method host : Bytes)
    (hs : List (Bytes × Bytes)) (bodyLen : Nat) (look : Bytes → Option Bytes)
    (sets fs : List (Bytes × Bytes)) (n : Bytes) (hn : n ≠ b!"host")
    (hset : setValue look sets n = some [])
    (h : proxyPlan pseudo minor method host hs bodyLen look sets = .forward fs) :
    fs.filter (fun f => wireName f.1 == n) = [] := by
  obtain ⟨_, mf, rfl, _⟩ := proxyPlan_forward pseudo minor method host hs bodyLen look sets fs h
  have hes := usableSets_not_refused look sets
  have hr := setValue_not_refused look sets n [] hset
  obtain ⟨e0, hf, hv0, hn0, hm0⟩ := find_mem_of_setValue look sets n [] hset
  have hfilter := filter_find_nodup (fun e : Bytes × Bytes => wireName e.1) n _ e0
    (usableSets_nodup look sets) hf
  have ne : ∀ x, x ∈ proxySetRefused → n ≠ x := fun x hx e => hr (e ▸ hx)
  rw [proxyFields_filter _ _ _ _ _ _ _ _ _ hn (ne _ refused_conn) (ne _ refused_cl) (ne _ refused_via)]
  have hF : (forwardable (keptClient (usableSets look sets) mf hs)).filter
      (fun f => wireName f.1 == n) = [] := by
    rw [List.filter_eq_nil_iff]
    intro f hf' hfn
    have hk := (forwardable_spec _ f hf').1
    unfold keptClient at hk
    have hk2 := (List.mem_filter.mp hk).2
    simp only [beq_iff_eq] at hfn
    have hc : (List.map (fun e => wireName e.1) (usableSets look sets)).contains (wireName f.1) = true :=
      List.contains_iff_mem.mpr (List.mem_map.mpr ⟨e0, hm0, hn0.trans hfn.symm⟩)
    rw [hc] at hk2
    simp at hk2
  have hX : ((usableSets look sets).filter (fun e => wireName e.1 != b!"host" && !e.2.isEmpty)).filter
      (fun f => wireName f.1 == n) = [] := by
    rw [List.filter_filter]
    have : (usableSets look sets).filter
        (fun e => (wireName e.1 == n) && (wireName e.1 != b!"host" && !e.2.isEmpty)) =
        ((usableSets look sets).filter (fun e => wireName e.1 == n)).filter
          (fun e => wireName e.1 != b!"host" && !e.2.isEmpty) := by
      rw [List.filter_filter]
      apply List.filter_congr
      intro x _
      exact Bool.and_comm _ _
    rw [this, hfilter]
    simp [hv0]
  have hM : (mfFields mf).filter (fun f => wireName f.1 == n) = [] := by
    cases mf <;> simp [mfFields, wn_mf, Ne.symm (ne _ refused_mf)]
  rw [hF, hX, hM]
  rfl

/-- **R36 (b): a field `proxy_set_header` sets to a non-empty value reaches the upstream exactly
once, with the expanded value**, replacing whatever the client sent under that name (`Host` is
`proxyPlan_host`). -/
theorem proxyPlan_set_value (pseudo : Bytes) (minor : Nat) (method host : Bytes)
    (hs : List (Bytes × Bytes)) (bodyLen : Nat) (look : Bytes → Option Bytes)
    (sets fs : List (Bytes × Bytes)) (n v : Bytes) (hn : n ≠ b!"host") (hv : v ≠ [])
    (hset : setValue look sets n = some v)
    (h : proxyPlan pseudo minor method host hs bodyLen look sets = .forward fs) :
    ∃ name, wireName name = n ∧ fs.filter (fun f => wireName f.1 == n) = [(name, v)] := by
  obtain ⟨_, mf, rfl, _⟩ := proxyPlan_forward pseudo minor method host hs bodyLen look sets fs h
  have hr := setValue_not_refused look sets n v hset
  obtain ⟨e0, hf, hv0, hn0, hm0⟩ := find_mem_of_setValue look sets n v hset
  have hfilter := filter_find_nodup (fun e : Bytes × Bytes => wireName e.1) n _ e0
    (usableSets_nodup look sets) hf
  have ne : ∀ x, x ∈ proxySetRefused → n ≠ x := fun x hx e => hr (e ▸ hx)
  refine ⟨e0.1, hn0, ?_⟩
  rw [proxyFields_filter _ _ _ _ _ _ _ _ _ hn (ne _ refused_conn) (ne _ refused_cl) (ne _ refused_via)]
  have hF : (forwardable (keptClient (usableSets look sets) mf hs)).filter
      (fun f => wireName f.1 == n) = [] := by
    rw [List.filter_eq_nil_iff]
    intro f hf' hfn
    have hk := (forwardable_spec _ f hf').1
    unfold keptClient at hk
    have hk2 := (List.mem_filter.mp hk).2
    simp only [beq_iff_eq] at hfn
    have hc : (List.map (fun e => wireName e.1) (usableSets look sets)).contains (wireName f.1) = true :=
      List.contains_iff_mem.mpr (List.mem_map.mpr ⟨e0, hm0, hn0.trans hfn.symm⟩)
    rw [hc] at hk2
    simp at hk2
  have hX : ((usableSets look sets).filter (fun e => wireName e.1 != b!"host" && !e.2.isEmpty)).filter
      (fun f => wireName f.1 == n) = [(e0.1, v)] := by
    rw [List.filter_filter]
    have : (usableSets look sets).filter
        (fun e => (wireName e.1 == n) && (wireName e.1 != b!"host" && !e.2.isEmpty)) =
        ((usableSets look sets).filter (fun e => wireName e.1 == n)).filter
          (fun e => wireName e.1 != b!"host" && !e.2.isEmpty) := by
      rw [List.filter_filter]
      apply List.filter_congr
      intro x _
      exact Bool.and_comm _ _
    rw [this, hfilter]
    have hv' : v.isEmpty = false := by cases v <;> simp_all
    simp [hn0, hn, hv0, hv']
    exact Prod.ext rfl hv0
  have hM : (mfFields mf).filter (fun f => wireName f.1 == n) = [] := by
    cases mf <;> simp [mfFields, wn_mf, Ne.symm (ne _ refused_mf)]
  rw [hF, hX, hM]
  rfl

theorem setHost_eq (es : List (Bytes × Bytes)) (dflt : Bytes) :
    setHost es dflt =
      match (es.find? (fun e => wireName e.1 == b!"host")).map (·.2) with
      | some v => if hostOk v then v else dflt
      | none => dflt := by
  unfold setHost
  cases es.find? (fun e => wireName e.1 == b!"host") <;> rfl

/-- **R36 (c), R31 kept: exactly one `Host` towards the upstream**: the `proxy_set_header Host`
value when it expands to a valid authority (`hostOk`, RFC 9112 §3.2), else the configured
upstream's. -/
theorem proxyPlan_host (pseudo : Bytes) (minor : Nat) (method host : Bytes)
    (hs : List (Bytes × Bytes)) (bodyLen : Nat) (look : Bytes → Option Bytes)
    (sets fs : List (Bytes × Bytes))
    (h : proxyPlan pseudo minor method host hs bodyLen look sets = .forward fs) :
    fs.filter (fun f => wireName f.1 == b!"host") =
      [(b!"Host", match setValue look sets b!"host" with
        | some v => if hostOk v then v else host
        | none => host)] := by
  obtain ⟨_, mf, rfl, _⟩ := proxyPlan_forward pseudo minor method host hs bodyLen look sets fs h
  rw [proxyFields_eq]
  simp only [List.filter_append, upstreamFields_host]
  have hX : ((usableSets look sets).filter (fun e => wireName e.1 != b!"host" && !e.2.isEmpty)).filter
      (fun f => wireName f.1 == b!"host") = [] := by
    rw [List.filter_eq_nil_iff]
    intro e he hev
    simp only [List.mem_filter, Bool.and_eq_true, bne_iff_ne, ne_eq] at he
    simp only [beq_iff_eq] at hev
    exact he.2.1 hev
  have hM : (mfFields mf).filter (fun f => wireName f.1 == b!"host") = [] := by
    cases mf <;> simp [mfFields, wn_mf]
  rw [hX, hM, setHost_eq]
  simp [wn_via, setValue]

/-- **R36 (c), R31 kept: `Content-Length` towards the upstream is exactly as without
`proxy_set_header`**: one, equal to the body's length, when there is a body or the method needs
one, else none. -/
theorem proxyPlan_cl (pseudo : Bytes) (minor : Nat) (method host : Bytes)
    (hs : List (Bytes × Bytes)) (bodyLen : Nat) (look : Bytes → Option Bytes)
    (sets fs : List (Bytes × Bytes))
    (h : proxyPlan pseudo minor method host hs bodyLen look sets = .forward fs) :
    fs.filter (fun f => wireName f.1 == b!"content-length") =
      if bodyLen > 0 || needsLength method then [(b!"Content-Length", decDigits bodyLen)] else [] := by
  obtain ⟨_, mf, rfl, _⟩ := proxyPlan_forward pseudo minor method host hs bodyLen look sets fs h
  have hes := usableSets_not_refused look sets
  rw [proxyFields_eq]
  simp only [List.filter_append, upstreamFields_cl]
  have hX : ((usableSets look sets).filter (fun e => wireName e.1 != b!"host" && !e.2.isEmpty)).filter
      (fun f => wireName f.1 == b!"content-length") = [] := by
    rw [List.filter_eq_nil_iff]
    intro e he hev
    have := hes e (List.mem_filter.mp he).1
    simp only [beq_iff_eq] at hev
    exact this (hev ▸ refused_cl)
  have hM : (mfFields mf).filter (fun f => wireName f.1 == b!"content-length") = [] := by
    cases mf <;> simp [mfFields, wn_mf]
  rw [hX, hM]
  simp [wn_via]

/-- **R36 (c), R31 kept: no hop-by-hop field towards the upstream except the proxy's own** `Host`,
`Connection: close` and `Content-Length`. -/
theorem proxyPlan_no_hop (pseudo : Bytes) (minor : Nat) (method host : Bytes)
    (hs : List (Bytes × Bytes)) (bodyLen : Nat) (look : Bytes → Option Bytes)
    (sets fs : List (Bytes × Bytes))
    (h : proxyPlan pseudo minor method host hs bodyLen look sets = .forward fs) :
    ∀ f ∈ fs, wireName f.1 ∈ hopByHop →
      f.1 = b!"Host" ∨ f = (b!"Connection", b!"close") ∨ f = (b!"Content-Length", decDigits bodyLen) := by
  obtain ⟨_, mf, rfl, _⟩ := proxyPlan_forward pseudo minor method host hs bodyLen look sets fs h
  have hes := usableSets_not_refused look sets
  intro f hf hhop
  rw [proxyFields_eq] at hf
  simp only [upstreamFields, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with (((((rfl | rfl) | hcl) | hfw) | hx) | hm) | rfl
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · split at hcl
    · simp at hcl; exact .inr (.inr hcl)
    · simp at hcl
  · exact absurd hhop (forwardable_spec _ f hfw).2.1
  · simp only [List.mem_filter, Bool.and_eq_true, bne_iff_ne, ne_eq] at hx
    rcases hop_sub _ hhop with e | e
    · exact absurd e hx.2.1
    · exact absurd e (hes f hx.1)
  · cases mf <;> simp [mfFields] at hm
    subst hm; rw [wn_mf] at hhop; exact absurd hhop (by decide)
  · rw [wn_via] at hhop; exact absurd hhop (by decide)

/-- **R36 (c), R31 kept: no request splitting towards the upstream.** The head has one line feed
per field plus the request line and the empty line, whatever the expanded values hold (names and
values are cleaned by `renderField`, R18). -/
theorem proxyHead_lf (m t : Bytes) (fs : List (Bytes × Bytes)) (h : ∀ c ∈ m ++ t, c ≠ 10) :
    (proxyHead m t fs).count 10 = fs.length + 2 := by
  simp only [proxyHead, List.count_append, upstreamLine_lf m t h, Proofs.flatMap_renderField_lf]
  have : crlf.count 10 = 1 := by decide
  rw [this]; omega

/-! ## Interim responses -/

/-- **R35 (1xx): an interim upstream answer is a 1xx other than 101, never the final one**
(`upstreamVerdict_final` says a final one is 200–599). -/
theorem upstreamVerdict_interim (head : Bytes) (code : Nat) (hs : List (Bytes × Bytes))
    (h : upstreamVerdict head = .interim code hs) :
    100 ≤ code ∧ code < 200 ∧ code ≠ 101 ∧ parseUpstreamHead head = some (code, hs) := by
  unfold upstreamVerdict at h
  split at h
  · simp at h
  · rename_i c fs hp
    split at h
    · rename_i hc
      split at h
      · simp at h
      · rename_i h101
        simp only [UpVerdict.interim.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨(parseUpstreamHead_spec head _ _ hp).1, hc, by simpa using h101, hp⟩
    · (repeat' split at h) <;> simp at h

/-- **R35 (1xx): interim answers go to HTTP/1.1 clients only, without framing fields.** An HTTP/1.0
client gets nothing (RFC 9110 §15.2: no 1xx to HTTP/1.0); an HTTP/1.1 client gets the status line
and the upstream's relayable fields (no hop-by-hop, `Content-Length` or `Transfer-Encoding`). -/
theorem interimWire_spec (minor code : Nat) (hs : List (Bytes × Bytes)) :
    interimWire 0 code hs = [] ∧
    (minor ≠ 0 → interimWire minor code hs = renderHead code (relayable hs) ∧
      ∀ f ∈ relayable hs, wireName f.1 ≠ b!"content-length" ∧ wireName f.1 ≠ b!"transfer-encoding") := by
  refine ⟨rfl, fun hm => ⟨by simp [interimWire, hm], fun f hf => ?_⟩⟩
  have := (relayable_spec hs f hf).2.1
  exact ⟨fun e => this (e ▸ by decide), fun e => this (e ▸ by decide)⟩

/-! ## TRACE is never proxied -/

/-- **R35 (TRACE): routing never proxies a TRACE** (it answers 405, as nginx does), so the
`Max-Forwards` rule for TRACE holds vacuously and a TRACE cannot echo the request back. -/
theorem route_proxy_not_trace (h : HttpConf) (sv : Server) (req : Request) (v : Vars) (np : NPath)
    (o : Bytes → Option Kind) (up : Upstream) (target : Bytes)
    (hr : (route h sv req v np).run o = .proxy up target) : req.method ≠ b!"TRACE" := by
  intro ht
  unfold route at hr
  split at hr
  · exact absurd hr (by unfold retAction; split <;> (try split) <;> simp [Step.run])
  · simp only at hr
    split at hr
    · exact absurd hr (by unfold retAction; split <;> (try split) <;> simp [Step.run])
    · simp [ht, Step.run] at hr
    · split at hr
      · simp [Step.run] at hr
      · split at hr
        · exact absurd hr (Proofs.noProxy_run o _ (Proofs.tryFiles_noProxy _ _ _ _ _ _ _) up target)
        · exact absurd hr (Proofs.noProxy_run o _ (Proofs.serveStatic_noProxy _ _ _ _) up target)

/-! ## `nginx -t` refuses a proxy_pass to the server itself -/

theorem elabServer_no_self_proxy (d : Directive) (sv : Server) (h : elabServer d = .ok sv) :
    selfProxy sv = none := by
  unfold elabServer at h
  rw [ebind_ok] at h
  obtain ⟨_, _, h⟩ := h
  rw [ebind_ok] at h
  obtain ⟨sv0, _, h⟩ := h
  rw [ebind_ok] at h
  obtain ⟨_, hc, h⟩ := h
  rw [ebind_ok] at h
  obtain ⟨_, _, h⟩ := h
  rw [epure_ok] at h
  subst h
  unfold checkSelfProxy at hc
  split at hc
  · cases hc
  · assumption

/-- **R35 (config): `nginx -t` refuses a `proxy_pass` that points back at its own server.** If the
configuration is accepted, no location of any server proxies to a host and port that reaches one
of that server's own listeners (`proxyHitsListen`: the same port, and the listener's address, or
a loopback/any address when it listens on every address). -/
theorem elabConfig_no_self_proxy (ds : List Directive) (cfg : Config) (w : List String)
    (h : elabConfig ds = .ok (cfg, w)) :
    ∀ sv ∈ cfg.http.servers, ∀ l ∈ sv.locations, ∀ up, l.proxy = some up →
      ∀ li ∈ sv.listens, proxyHitsListen up li = false := by
  obtain ⟨st, hst, hhttp, rfl, _⟩ := elabConfig_ok ds cfg w h
  rcases mainFold_http ds {} st hst with ⟨e, _, _⟩ | ⟨_, _, hd, _, hh⟩
  · rw [hhttp] at e; cases e
  obtain ⟨hb, _, _, hf⟩ := elabHttp_ok hd _ hh
  obtain ⟨svs, hsvs, he⟩ := httpFold_servers hb {} _ hf
  intro sv hsv l hl up hup li hli
  have hsv' : sv ∈ svs := by rw [he] at hsv; simpa using hsv
  obtain ⟨sd, _, sv0, hsv0, hsveq⟩ := Forall2.mem_right hsvs sv hsv'
  have hn := elabServer_no_self_proxy sd sv0 hsv0
  have hn' : selfProxy sv = none := by rw [hsveq]; exact hn
  unfold selfProxy at hn'
  rw [List.findSome?_eq_none_iff] at hn'
  have := hn' l hl
  rw [hup] at this
  simp only [Option.bind_some, Option.map_eq_none_iff, List.find?_eq_none] at this
  simpa using this li hli

/-! ## Vectors -/

/-- `nginx -t` and the proxy loop: a `proxy_pass` to the server's own port on a loopback or "any"
address, or on its own listen address, is refused; another port, or another address than the one
it listens on, is accepted. `proxy_set_header`: a field the proxy owns, a duplicate, and an
unknown variable are refused; clearing a field and the usual forms are accepted. -/
theorem vector_proxy_config :
    elabOk b!"http { server { listen 8080; location / { proxy_pass http://127.0.0.1:8080; } } }" = false ∧
    elabOk b!"http { server { listen 8080; location / { proxy_pass http://localhost:8080/; } } }" = false ∧
    elabOk b!"http { server { location / { proxy_pass http://127.0.0.1; } } }" = false ∧
    elabOk b!"http { server { listen 10.0.0.5:8080; location / { proxy_pass http://10.0.0.5:8080; } } }" = false ∧
    elabOk b!"http { server { listen 0.0.0.0:8080; location / { proxy_pass http://[::1]:8080; } } }" = false ∧
    elabOk b!"http { server { listen 8080; location / { proxy_pass http://127.0.0.1:8081; } } }" = true ∧
    elabOk b!"http { server { listen 10.0.0.5:8080; location / { proxy_pass http://127.0.0.1:8080; } } }" = true ∧
    elabOk b!"http { server { location / { proxy_set_header Content-Length 5; } } }" = false ∧
    elabOk b!"http { server { location / { proxy_set_header Via x; } } }" = false ∧
    elabOk b!"http { server { location / { proxy_set_header connection close; } } }" = false ∧
    elabOk b!"http { server { location / { proxy_set_header X-A 1; proxy_set_header x-a 2; } } }" = false ∧
    elabOk b!"http { server { location / { proxy_set_header X-A $nope; } } }" = false ∧
    elabOk b!"http { proxy_set_header Authorization \"\"; server { location / { proxy_set_header X-Real-IP $remote_addr; proxy_set_header Host $host; proxy_set_header X-F $proxy_add_x_forwarded_for; proxy_set_header X-U \"${http_user_agent}\"; } } }" = true := by
  decide +kernel

/-- A tiny request for the vectors. -/
def pxVars : Vars :=
  { uri := b!"/a", requestUri := b!"/a?x", args := b!"x", host := b!"site", method := b!"GET",
    remoteAddr := b!"10.1.2.3", serverPort := b!"80" }

def pxUp : Upstream := { host := "up", port := 8080, uri := none }

def pxHs : List (Bytes × Bytes) :=
  [(b!"host", b!"site"), (b!"authorization", b!"Basic eDp5"), (b!"x-forwarded-for", b!"1.1.1.1"),
   (b!"x-real-ip", b!"6.6.6.6"), (b!"via", b!"1.1 front")]

/-- `proxy_set_header` end to end: `Authorization ""` removes the client's credentials,
`X-Real-IP $remote_addr` replaces the client's own value, `Host $host` sets the site's name,
`$proxy_add_x_forwarded_for` appends the client address; the client's `Via` is kept and this
server's entry appended; a `Via` naming the pseudonym is a loop; `OPTIONS` with
`Max-Forwards: 0` is answered here, with `3` it is forwarded with `2`. -/
theorem vector_proxy_plan :
    proxyPlan b!"lnginx-ab" 1 b!"GET" b!"up:8080" pxHs 0 (proxyLookup pxHs pxVars pxUp)
      [(b!"Authorization", b!""), (b!"X-Real-IP", b!"$remote_addr"), (b!"Host", b!"$host"),
       (b!"X-Forwarded-For", b!"$proxy_add_x_forwarded_for")] =
      .forward [(b!"Host", b!"site"), (b!"Connection", b!"close"), (b!"via", b!"1.1 front"),
        (b!"X-Real-IP", b!"10.1.2.3"), (b!"X-Forwarded-For", b!"1.1.1.1, 10.1.2.3"),
        (b!"Via", b!"1.1 lnginx-ab")] ∧
    proxyPlan b!"lnginx-ab" 1 b!"GET" b!"up:8080" [(b!"via", b!"1.0 x, 1.1 lnginx-ab")] 0
      (proxyLookup [] pxVars pxUp) [] = .loop ∧
    proxyPlan b!"lnginx-ab" 1 b!"OPTIONS" b!"up:8080" [(b!"max-forwards", b!"0")] 0
      (proxyLookup [] pxVars pxUp) [] = .options ∧
    proxyPlan b!"lnginx-ab" 0 b!"OPTIONS" b!"up:8080" [(b!"max-forwards", b!"3")] 0
      (proxyLookup [] pxVars pxUp) [] =
      .forward [(b!"Host", b!"up:8080"), (b!"Connection", b!"close"), (b!"Max-Forwards", b!"2"),
        (b!"Via", b!"1.0 lnginx-ab")] ∧
    proxyPlan b!"lnginx-ab" 1 b!"OPTIONS" b!"up:8080" [(b!"max-forwards", b!"x")] 0
      (proxyLookup [] pxVars pxUp) [] = .badMaxForwards := by
  decide +kernel

/-- Interim vectors: a 103 is relayed to an HTTP/1.1 client without its `Content-Length`, and to
an HTTP/1.0 client not at all. -/
theorem vector_interim :
    interimWire 1 103 [(b!"link", b!"</x>"), (b!"content-length", b!"5")] =
      b!"HTTP/1.1 103 Early Hints\r\nlink: </x>\r\n\r\n" ∧
    interimWire 0 103 [(b!"link", b!"</x>")] = [] := by
  decide +kernel

end LeanNginx.Spec
