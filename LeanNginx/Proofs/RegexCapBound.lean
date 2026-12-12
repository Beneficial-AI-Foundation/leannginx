import LeanNginx.Proofs.RegexCapSpec
/-!
The capture machine holds at most `(leafConts P.prog []).length + 1` threads, whatever the input
(`capState_length`): threads with the same key are merged, and every key is `none` (a finished
match) or one of `leafConts P.prog []`.
-/

set_option linter.unusedSimpArgs false

namespace LeanNginx.Proofs
open LeanNginx

/-- Every term pushed in a stack of shapes has its keys in `L`. -/
def stackOK (L : List (CClass × List CapShape)) : List CapShape → Prop
  | [] => True
  | .re t :: k => (∀ y ∈ leafConts t k, y ∈ L) ∧ stackOK L k
  | .close _ :: k => stackOK L k

theorem expT_keys : ∀ (t : TRe) (c : Caps) (p : Nat) (k : List CapShape) (x : CClass) (st : List Item)
    (c' : Caps), CapTh.wait x st c' ∈ expT t c p → (x, st.map Item.shape ++ k) ∈ leafConts t k := by
  intro t
  induction t with
  | none => intro c p k x st c' h; simp [expT] at h
  | eps => intro c p k x st c' h; simp [expT] at h
  | cls y =>
    intro c p k x st c' h
    simp only [expT, List.mem_singleton, CapTh.wait.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    simp [leafConts]
  | seq a b iha ihb =>
    intro c p k x st c' h
    simp only [expT, List.mem_flatMap] at h
    obtain ⟨ev, hev, h⟩ := h
    simp only [leafConts, List.mem_append]
    cases ev with
    | wait x0 st0 c0 =>
      simp only [List.mem_singleton, CapTh.wait.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      left
      have := iha c p (.re b :: k) x st0 c' hev
      simpa [List.map_append, List.append_assoc, Item.shape] using this
    | fin c0 => right; exact ihb c0 p k x st c' h
  | alt a b sw iha ihb =>
    intro c p k x st c' h
    simp only [leafConts, List.mem_append]
    cases sw
    · simp only [expT, Bool.false_eq_true, if_false, List.mem_append] at h
      rcases h with h | h
      · exact Or.inl (iha c p k x st c' h)
      · exact Or.inr (ihb c p k x st c' h)
    · simp only [expT, if_true, List.mem_append] at h
      rcases h with h | h
      · exact Or.inr (ihb c p k x st c' h)
      · exact Or.inl (iha c p k x st c' h)
  | star a g iha =>
    intro c p k x st c' h
    simp only [leafConts]
    have hm : CapTh.wait x st c' ∈ (expT a c p).map (CapTh.push (.re (.star a g))) := by
      cases g
      · simp only [expT, Bool.false_eq_true, if_false, List.mem_cons] at h
        rcases h with h | h
        · cases h
        · exact h
      · simp only [expT, if_true, List.mem_append, List.mem_singleton] at h
        rcases h with h | h
        · exact h
        · cases h
    simp only [List.mem_map] at hm
    obtain ⟨ev, hev, he⟩ := hm
    cases ev with
    | wait x0 st0 c0 =>
      simp only [CapTh.push, CapTh.wait.injEq] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      have := iha c p (.re (.star a g) :: k) x0 st0 c0 hev
      simpa [List.map_append, List.append_assoc, Item.shape] using this
    | fin c0 => simp [CapTh.push] at he
  | group i a iha =>
    intro c p k x st c' h
    simp only [leafConts]
    simp only [expT, List.mem_map] at h
    obtain ⟨ev, hev, he⟩ := h
    cases ev with
    | wait x0 st0 c0 =>
      simp only [CapTh.closeAt, CapTh.wait.injEq] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      have := iha c p (.close i :: k) x0 st0 c0 hev
      simpa [List.map_append, List.append_assoc, Item.shape] using this
    | fin c0 => simp [CapTh.closeAt] at he

theorem leafConts_ok (L : List (CClass × List CapShape)) : ∀ (t : TRe) (k : List CapShape),
    (∀ y ∈ leafConts t k, y ∈ L) → stackOK L k → ∀ x sh, (x, sh) ∈ leafConts t k → stackOK L sh := by
  intro t
  induction t with
  | none => intro k _ _ x sh h; simp [leafConts] at h
  | eps => intro k _ _ x sh h; simp [leafConts] at h
  | cls y =>
    intro k _ hk x sh h
    simp only [leafConts, List.mem_singleton, Prod.mk.injEq] at h
    rw [h.2]; exact hk
  | seq a b iha ihb =>
    intro k hsub hk x sh h
    simp only [leafConts, List.mem_append] at h hsub
    rcases h with h | h
    · exact iha (.re b :: k) (fun y hy => hsub y (Or.inl hy))
        ⟨fun y hy => hsub y (Or.inr hy), hk⟩ x sh h
    · exact ihb k (fun y hy => hsub y (Or.inr hy)) hk x sh h
  | alt a b sw iha ihb =>
    intro k hsub hk x sh h
    simp only [leafConts, List.mem_append] at h hsub
    rcases h with h | h
    · exact iha k (fun y hy => hsub y (Or.inl hy)) hk x sh h
    · exact ihb k (fun y hy => hsub y (Or.inr hy)) hk x sh h
  | star a g iha =>
    intro k hsub hk x sh h
    simp only [leafConts] at h hsub
    exact iha (.re (.star a g) :: k) hsub ⟨by simpa [leafConts] using hsub, hk⟩ x sh h
  | group i a iha =>
    intro k hsub hk x sh h
    simp only [leafConts] at h hsub
    exact iha (.close i :: k) hsub hk x sh h

/-- The threads `L` allows: every waiting thread's key is in `L`, its stack `stackOK`. -/
def Good (L : List (CClass × List CapShape)) (es : List CapTh) : Prop :=
  ∀ x st c, CapTh.wait x st c ∈ es → (x, st.map Item.shape) ∈ L ∧ stackOK L (st.map Item.shape)

theorem expS_good (L : List (CClass × List CapShape)) : ∀ (st : List Item) (c : Caps) (p : Nat),
    stackOK L (st.map Item.shape) → Good L (expS st c p)
  | [], c, p, _ => by intro x st c' h; simp [expS] at h
  | .re t :: k, c, p, hok => by
    intro x st c' h
    simp only [List.map_cons, Item.shape, stackOK] at hok
    simp only [expS, List.mem_flatMap] at h
    obtain ⟨ev, hev, h⟩ := h
    cases ev with
    | wait x0 st0 c0 =>
      simp only [List.mem_singleton, CapTh.wait.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      have hm := expT_keys t c p (k.map Item.shape) x st0 c' hev
      rw [List.map_append]
      exact ⟨hok.1 _ hm, leafConts_ok L t _ hok.1 hok.2 x _ hm⟩
    | fin c0 => exact expS_good L k c0 p hok.2 x st c' h
  | .close i q :: k, c, p, hok => by
    simp only [List.map_cons, Item.shape, stackOK] at hok
    simp only [expS]
    exact expS_good L k _ p hok

theorem step_good (L : List (CClass × List CapShape)) (es : List CapTh) (b : UInt8) (p : Nat) (h : Good L es) :
    Good L (es.flatMap (stepEv b p)) := by
  intro x st c hm
  simp only [List.mem_flatMap] at hm
  obtain ⟨ev, hev, hm⟩ := hm
  cases ev with
  | fin c0 => simp [stepEv] at hm
  | wait x0 st0 c0 =>
    simp only [stepEv] at hm
    split at hm
    · exact expS_good L st0 c0 (p + 1) (h x0 st0 c0 hev).2 x st c hm
    · simp at hm

theorem dedupeGo_sub : ∀ (seen : List (Option (CClass × List CapShape))) (es : List CapTh) (e : CapTh),
    e ∈ dedupeGo seen es → e ∈ es
  | _, [], e, h => by simp [dedupeGo] at h
  | seen, x :: es, e, h => by
    simp only [dedupeGo] at h
    split at h
    · exact List.mem_cons_of_mem _ (dedupeGo_sub seen es e h)
    · rcases List.mem_cons.mp h with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (dedupeGo_sub _ es e h)

theorem dedupeGo_nodup : ∀ (seen : List (Option (CClass × List CapShape))) (es : List CapTh),
    ((dedupeGo seen es).map CapTh.key).Nodup ∧ ∀ e ∈ dedupeGo seen es, e.key ∉ seen
  | _, [] => by simp [dedupeGo]
  | seen, x :: es => by
    simp only [dedupeGo]
    split
    · exact dedupeGo_nodup seen es
    · rename_i hx
      obtain ⟨h1, h2⟩ := dedupeGo_nodup (x.key :: seen) es
      refine ⟨?_, ?_⟩
      · simp only [List.map_cons, List.nodup_cons]
        refine ⟨fun hm => ?_, h1⟩
        obtain ⟨e, he, hk⟩ := List.mem_map.mp hm
        exact h2 e he (by rw [hk]; exact List.mem_cons_self)
      · intro e he
        rcases List.mem_cons.mp he with rfl | he
        · exact hx
        · exact fun hm => h2 e he (List.mem_cons_of_mem _ hm)

theorem dedupe_good (L : List (CClass × List CapShape)) (es : List CapTh) (h : Good L es) : Good L (dedupe es) :=
  fun x st c hm => h x st c (dedupeGo_sub [] es _ hm)

theorem nodup_length_le {α : Type} [DecidableEq α] : ∀ (l m : List α), l.Nodup → (∀ x ∈ l, x ∈ m) →
    l.length ≤ m.length
  | [], _, _, _ => Nat.zero_le _
  | x :: l, m, hn, hs => by
    rw [List.nodup_cons] at hn
    have hx : x ∈ m := hs x List.mem_cons_self
    have := nodup_length_le l (m.erase x) hn.2 (fun y hy => by
      have hyx : y ≠ x := fun e => hn.1 (e ▸ hy)
      exact (List.mem_erase_of_ne hyx).mpr (hs y (List.mem_cons_of_mem _ hy)))
    rw [List.length_erase_of_mem hx] at this
    have hpos : 0 < m.length := List.length_pos_of_mem hx
    simp only [List.length_cons]
    omega

theorem dedupe_length (L : List (CClass × List CapShape)) (es : List CapTh) (h : Good L es) :
    (dedupe es).length ≤ L.length + 1 := by
  have hn := (dedupeGo_nodup [] es).1
  have := nodup_length_le ((dedupe es).map CapTh.key) (none :: L.map some) hn (fun k hk => by
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hk
    cases e with
    | fin c => simp [CapTh.key]
    | wait x st c =>
      have := (dedupe_good L es h x st c he).1
      simp only [CapTh.key, List.mem_cons, reduceCtorEq, List.mem_map, Option.some.injEq, false_or]
      exact ⟨_, this, rfl⟩)
  simpa using this

theorem vmTrace_good (L : List (CClass × List CapShape)) : ∀ (s : Bytes) (es : List CapTh) (p : Nat),
    Good L es → Good L (vmTrace es p s) ∧ ∃ es0, vmTrace es p s = es ∨ vmTrace es p s = dedupe es0 ∧ Good L es0
  | [], es, p, h => ⟨h, es, Or.inl rfl⟩
  | b :: s, es, p, h => by
    have h1 := dedupe_good L _ (step_good L es b p h)
    obtain ⟨h2, es0, h3⟩ := vmTrace_good L s _ (p + 1) h1
    refine ⟨h2, ?_⟩
    simp only [vmTrace]
    rcases h3 with h3 | h3
    · exact ⟨_, Or.inr ⟨h3, step_good L es b p h⟩⟩
    · exact ⟨es0, Or.inr h3⟩

/-- **The capture machine holds at most `(leafConts P.prog []).length + 1` threads**, after any
input: a constant of the pattern. -/
theorem capState_length (P : CapProg) (u : Bytes) :
    (capState P u).length ≤ (leafConts P.prog []).length + 1 := by
  let L := leafConts P.prog []
  have h0 : Good L (expS [.re P.prog] (capsInit P) 0) :=
    expS_good L _ _ _ ⟨fun y hy => by simpa using hy, trivial⟩
  obtain ⟨_, es0, h⟩ := vmTrace_good L u _ 0 (dedupe_good L _ h0)
  unfold capState
  rcases h with h | ⟨h, hg⟩
  · rw [h]; exact dedupe_length L _ h0
  · rw [h]; exact dedupe_length L _ hg

/-- **The thread keys never repeat**, and every waiting thread's key is one of `leafConts`. -/
theorem capState_keys (P : CapProg) (u : Bytes) :
    ((capState P u).map CapTh.key).Nodup ∧
      ∀ x st c, CapTh.wait x st c ∈ capState P u → (x, st.map Item.shape) ∈ leafConts P.prog [] := by
  let L := leafConts P.prog []
  have h0 : Good L (expS [.re P.prog] (capsInit P) 0) :=
    expS_good L _ _ _ ⟨fun y hy => by simpa using hy, trivial⟩
  obtain ⟨hg, es0, h⟩ := vmTrace_good L u _ 0 (dedupe_good L _ h0)
  refine ⟨?_, fun x st c hm => (hg x st c hm).1⟩
  unfold capState
  rcases h with h | ⟨h, _⟩
  · rw [h]; exact (dedupeGo_nodup [] _).1
  · rw [h]; exact (dedupeGo_nodup [] _).1

/-- The machine reads the input once, byte by byte: its answer on `u ++ v` is the run on `v` from
the threads it holds after `u` (`capState`). -/
theorem vmRun_trace : ∀ (u v : Bytes) (es : List CapTh) (p : Nat),
    vmRun es p (u ++ v) = vmRun (vmTrace es p u) (p + u.length) v
  | [], v, es, p => by simp [vmTrace]
  | b :: u, v, es, p => by
    simp only [List.cons_append, vmRun, vmTrace, List.length_cons]
    rw [vmRun_trace u v _ (p + 1)]
    congr 1; omega

theorem capMatch_trace (P : CapProg) (u v : Bytes) :
    capMatch P (u ++ v) = vmRun (capState P u) u.length v := by
  unfold capMatch capState
  rw [vmRun_trace]; simp

end LeanNginx.Proofs
