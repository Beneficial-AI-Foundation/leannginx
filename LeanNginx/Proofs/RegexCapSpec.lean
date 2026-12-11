import LeanNginx.RegexCap
import LeanNginx.Proofs.RegexRepeat
/-!
The thread machine `capMatch` against PCRE's backtracking order `pcreMatches`: it returns the
first match of the list (`capMatch_eq_pcreFirst`). Also: what a term matches in PCRE's order is
what its erasure matches in the language semantics (`parses_sound`, `parses_complete`), and the
threads never hold two threads with the same key, all from `leafConts` (`vmRun_keys`).
-/

set_option linter.unusedSimpArgs false

namespace LeanNginx.Proofs
open LeanNginx

/-! ## Unfolding -/

theorem parses_star (a : TRe) (g : Bool) (c : Caps) (p : Nat) (s : Bytes) :
    (TRe.star a g).parses c p s =
      (let more := (a.parses c p s).flatMap fun e =>
          if e.2.2.length < s.length then (TRe.star a g).parses e.1 e.2.1 e.2.2 else [e]
        if g then more ++ [(c, p, s)] else (c, p, s) :: more) := by
  rw [TRe.parses]
  simp only [dite_eq_ite]

theorem flatMap_congr_mem {α β : Type} (l : List α) (f g : α → List β) (h : ∀ a ∈ l, f a = g a) :
    l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons]
    rw [h x List.mem_cons_self, ih (fun a ha => h a (List.mem_cons_of_mem _ ha))]

theorem flatMap_congr_fun {α β : Type} (l : List α) (f g : α → List β) (h : ∀ a, f a = g a) :
    l.flatMap f = l.flatMap g := flatMap_congr_mem l f g (fun a _ => h a)

/-! ## PCRE's order and the language: the same matches -/

/-- Every way `t` matches in PCRE's order consumes a word its erasure matches. -/
theorem parses_sound : ∀ (t : TRe) (c : Caps) (p : Nat) (s : Bytes) (e : Caps × Nat × Bytes),
    e ∈ t.parses c p s → ∃ m, s = m ++ e.2.2 ∧ Matches t.erase m := by
  intro t
  induction t with
  | none => intro c p s e h; simp [TRe.parses] at h
  | eps =>
    intro c p s e h
    simp only [TRe.parses, List.mem_singleton] at h
    subst h; exact ⟨[], rfl, .eps⟩
  | cls k =>
    intro c p s e h
    cases s with
    | nil => simp [TRe.parses] at h
    | cons x s' =>
      by_cases hx : k.mem x = true
      · simp only [TRe.parses, hx, if_true, List.mem_singleton] at h
        subst h; exact ⟨[x], rfl, .cls hx⟩
      · simp [TRe.parses, hx] at h
  | seq a b iha ihb =>
    intro c p s e h
    simp only [TRe.parses, List.mem_flatMap] at h
    obtain ⟨e1, h1, h2⟩ := h
    obtain ⟨m1, hs, hm1⟩ := iha c p s e1 h1
    obtain ⟨m2, hs2, hm2⟩ := ihb _ _ _ e h2
    refine ⟨m1 ++ m2, ?_, .seq hm1 hm2⟩
    rw [hs, hs2, List.append_assoc]
  | alt a b sw iha ihb =>
    intro c p s e h
    cases sw
    · simp only [TRe.parses, Bool.false_eq_true, if_false, List.mem_append] at h
      rcases h with h | h
      · obtain ⟨m, hs, hm⟩ := iha c p s e h; exact ⟨m, hs, .altL hm⟩
      · obtain ⟨m, hs, hm⟩ := ihb c p s e h; exact ⟨m, hs, .altR hm⟩
    · simp only [TRe.parses, if_true, List.mem_append] at h
      rcases h with h | h
      · obtain ⟨m, hs, hm⟩ := ihb c p s e h; exact ⟨m, hs, .altR hm⟩
      · obtain ⟨m, hs, hm⟩ := iha c p s e h; exact ⟨m, hs, .altL hm⟩
  | group i a iha =>
    intro c p s e h
    simp only [TRe.parses, List.mem_map] at h
    obtain ⟨e1, h1, rfl⟩ := h
    exact iha c p s e1 h1
  | star a g iha =>
    suffices H : ∀ n (c : Caps) (p : Nat) (s : Bytes) (e : Caps × Nat × Bytes), s.length < n →
        e ∈ (TRe.star a g).parses c p s → ∃ m, s = m ++ e.2.2 ∧ Matches (TRe.star a g).erase m from
      fun c p s e h => H _ c p s e (Nat.lt_succ_self _) h
    intro n
    induction n with
    | zero => intro c p s e hn; omega
    | succ n ihn =>
      intro c p s e hn h
      rw [parses_star] at h
      have hmore : ∀ e, e ∈ (a.parses c p s).flatMap (fun e =>
          if e.2.2.length < s.length then (TRe.star a g).parses e.1 e.2.1 e.2.2 else [e]) →
          ∃ m, s = m ++ e.2.2 ∧ Matches (TRe.star a g).erase m := by
        intro e he
        simp only [List.mem_flatMap] at he
        obtain ⟨e1, h1, h2⟩ := he
        obtain ⟨m1, hs, hm1⟩ := iha c p s e1 h1
        split at h2
        · rename_i hlt
          obtain ⟨m2, hs2, hm2⟩ := ihn _ _ _ e (by omega) h2
          refine ⟨m1 ++ m2, ?_, ?_⟩
          · rw [hs, hs2, List.append_assoc]
          · exact .starCons hm1 hm2
        · simp only [List.mem_singleton] at h2
          subst h2
          refine ⟨m1, hs, ?_⟩
          have := Matches.starCons hm1 (Matches.starNil (a := a.erase))
          rw [List.append_nil] at this
          exact this
      cases g
      · simp only [Bool.false_eq_true, if_false, List.mem_cons] at h
        rcases h with rfl | h
        · exact ⟨[], rfl, .starNil⟩
        · exact hmore e h
      · simp only [if_true, List.mem_append, List.mem_singleton] at h
        rcases h with h | rfl
        · exact hmore e h
        · exact ⟨[], rfl, .starNil⟩

theorem parses_rest_le (t : TRe) (c : Caps) (p : Nat) (s : Bytes) (e : Caps × Nat × Bytes)
    (h : e ∈ t.parses c p s) : e.2.2.length ≤ s.length := by
  obtain ⟨m, hs, _⟩ := parses_sound t c p s e h
  rw [hs, List.length_append]; omega

/-- Every word the erasure matches is consumed by some way of `t` in PCRE's order, whatever
follows it. -/
theorem parses_complete : ∀ (t : TRe) (m : Bytes), Matches t.erase m →
    ∀ (c : Caps) (p : Nat) (r : Bytes), ∃ e ∈ t.parses c p (m ++ r), e.2.2 = r := by
  intro t
  induction t with
  | none => intro m h; cases h
  | eps =>
    intro m h c p r
    cases h
    exact ⟨(c, p, r), by simp [TRe.parses], rfl⟩
  | cls k =>
    intro m h c p r
    cases h with
    | cls hx => exact ⟨(c, p + 1, r), by simp [TRe.parses, hx], rfl⟩
  | seq a b iha ihb =>
    intro m h c p r
    cases h with
    | seq h1 h2 =>
      rename_i m1 m2
      obtain ⟨e1, he1, hr1⟩ := iha m1 h1 c p (m2 ++ r)
      obtain ⟨e2, he2, hr2⟩ := ihb m2 h2 e1.1 e1.2.1 r
      refine ⟨e2, ?_, hr2⟩
      simp only [TRe.parses, List.mem_flatMap]
      refine ⟨e1, by rw [List.append_assoc]; exact he1, ?_⟩
      rw [hr1]; exact he2
  | alt a b sw iha ihb =>
    intro m h c p r
    cases h with
    | altL h =>
      obtain ⟨e, he, hr⟩ := iha m h c p r
      exact ⟨e, by cases sw <;> simp [TRe.parses, he], hr⟩
    | altR h =>
      obtain ⟨e, he, hr⟩ := ihb m h c p r
      exact ⟨e, by cases sw <;> simp [TRe.parses, he], hr⟩
  | group i a iha =>
    intro m h c p r
    obtain ⟨e, he, hr⟩ := iha m h c p r
    exact ⟨(capPut e.1 i p e.2.1, e.2.1, e.2.2), by simp only [TRe.parses, List.mem_map]; exact ⟨e, he, rfl⟩, hr⟩
  | star a g iha =>
    suffices H : ∀ n (m : Bytes), m.length < n → Matches (.star a.erase) m →
        ∀ (c : Caps) (p : Nat) (r : Bytes), ∃ e ∈ (TRe.star a g).parses c p (m ++ r), e.2.2 = r from
      fun m h => H _ m (Nat.lt_succ_self _) h
    intro n
    induction n with
    | zero => intro m hn; omega
    | succ n ihn =>
      intro m hn h c p r
      rw [parses_star]
      cases m with
      | nil =>
        refine ⟨(c, p, r), ?_, rfl⟩
        cases g <;> simp
      | cons x s =>
        obtain ⟨s1, t1, hs, h1, h2⟩ := star_cons_inv h x s rfl
        obtain ⟨e1, he1, hr1⟩ := iha (x :: s1) h1 c p (t1 ++ r)
        have hlt : t1.length < n := by simp [hs] at hn; omega
        obtain ⟨e2, he2, hr2⟩ := ihn t1 hlt h2 e1.1 e1.2.1 r
        have hmem : e2 ∈ (a.parses c p (x :: s ++ r)).flatMap (fun e =>
            if e.2.2.length < (x :: s ++ r).length then (TRe.star a g).parses e.1 e.2.1 e.2.2 else [e]) := by
          simp only [List.mem_flatMap]
          refine ⟨e1, by rw [hs]; simpa [List.append_assoc] using he1, ?_⟩
          have hl : e1.2.2.length < (x :: s ++ r).length := by
            rw [hr1, hs]; simp only [List.length_append, List.length_cons]; omega
          rw [if_pos hl, hr1]; exact he2
        refine ⟨e2, ?_, hr2⟩
        cases g
        · simp only [Bool.false_eq_true, if_false, List.mem_cons]; exact Or.inr hmem
        · simp only [if_true, List.mem_append]; exact Or.inl hmem

/-! ## The positions and rests of PCRE's order do not depend on the captures -/

def proj (e : Caps × Nat × Bytes) : Nat × Bytes := (e.2.1, e.2.2)

theorem flatMap_map_proj {α : Type} (l : List α) (F : α → List (Caps × Nat × Bytes))
    (π : α → Nat × Bytes) (H : Nat × Bytes → List (Nat × Bytes))
    (h : ∀ e, (F e).map proj = H (π e)) : (l.flatMap F).map proj = (l.map π).flatMap H := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [List.flatMap_cons, List.map_append, List.map_cons, h, ih]

theorem parses_proj : ∀ (t : TRe) (c c' : Caps) (p : Nat) (s : Bytes),
    (t.parses c p s).map proj = (t.parses c' p s).map proj := by
  intro t
  induction t with
  | none => intro c c' p s; simp [TRe.parses]
  | eps => intro c c' p s; simp [TRe.parses, proj]
  | cls k => intro c c' p s; cases s <;> simp [TRe.parses, proj]; split <;> simp [proj]
  | seq a b iha ihb =>
    intro c c' p s
    simp only [TRe.parses]
    have hb : ∀ c0 : Caps, ((a.parses c0 p s).flatMap fun e => b.parses e.1 e.2.1 e.2.2).map proj =
        ((a.parses c0 p s).map proj).flatMap (fun q => (b.parses [] q.1 q.2).map proj) :=
      fun c0 => flatMap_map_proj _ _ proj _ (fun e => ihb _ _ _ _)
    rw [hb c, hb c', iha c c']
  | alt a b sw iha ihb =>
    intro c c' p s
    cases sw <;> simp only [TRe.parses, Bool.false_eq_true, if_false, if_true, List.map_append, iha c c',
      ihb c c']
  | group i a iha =>
    intro c c' p s
    simp only [TRe.parses, List.map_map]
    have : ∀ c0 : Caps, (a.parses c0 p s).map (proj ∘ fun e => (capPut e.1 i p e.2.1, e.2.1, e.2.2)) =
        (a.parses c0 p s).map proj := fun c0 => List.map_congr_left (fun e _ => rfl)
    rw [this, this, iha c c']
  | star a g iha =>
    suffices H : ∀ n (c c' : Caps) (p : Nat) (s : Bytes), s.length < n →
        ((TRe.star a g).parses c p s).map proj = ((TRe.star a g).parses c' p s).map proj from
      fun c c' p s => H _ c c' p s (Nat.lt_succ_self _)
    intro n
    induction n with
    | zero => intro c c' p s hn; omega
    | succ n ihn =>
      intro c c' p s hn
      rw [parses_star, parses_star]
      have hm : ∀ c0 : Caps, ((a.parses c0 p s).flatMap fun e =>
            if e.2.2.length < s.length then (TRe.star a g).parses e.1 e.2.1 e.2.2 else [e]).map proj =
          ((a.parses [] p s).map proj).flatMap (fun q =>
            if q.2.length < s.length then ((TRe.star a g).parses [] q.1 q.2).map proj else [q]) := by
        intro c0
        rw [flatMap_map_proj _ _ proj (fun q =>
            if q.2.length < s.length then ((TRe.star a g).parses [] q.1 q.2).map proj else [q]) (fun e => by
          by_cases hl : e.2.2.length < s.length
          · simp only [proj, hl, ↓reduceIte]; exact ihn e.1 [] e.2.1 e.2.2 (by omega)
          · simp [proj, hl]), iha c0 []]
      cases g
      · simp only [Bool.false_eq_true, if_false, List.map_cons, hm, proj]
      · simp only [if_true, List.map_append, hm, List.map_cons, List.map_nil, proj]

/-! ## Stacks -/

/-- What a stack matches, in PCRE's order, followed by `f`. -/
def btK {β : Type} : List Item → (Caps → Nat → Bytes → List β) → Caps → Nat → Bytes → List β
  | [], f, c, p, s => f c p s
  | .re t :: k, f, c, p, s => (t.parses c p s).flatMap fun e => btK k f e.1 e.2.1 e.2.2
  | .close i q :: k, f, c, p, s => btK k f (capPut c i q p) p s

theorem btK_append {β : Type} (f : Caps → Nat → Bytes → List β) :
    ∀ (st k : List Item) (c : Caps) (p : Nat) (s : Bytes),
      btK (st ++ k) f c p s = btK st (btK k f) c p s
  | [], k, c, p, s => rfl
  | .re t :: st, k, c, p, s => by
    simp only [List.cons_append, btK]
    exact flatMap_congr_fun _ _ _ (fun e => btK_append f st k _ _ _)
  | .close i q :: st, k, c, p, s => by
    simp only [List.cons_append, btK]; exact btK_append f st k _ _ _

theorem btK_congr {β : Type} : ∀ (st : List Item) (f f' : Caps → Nat → Bytes → List β) (c : Caps)
    (p : Nat) (s : Bytes), (∀ c q r, r.length ≤ s.length → f c q r = f' c q r) →
      btK st f c p s = btK st f' c p s
  | [], f, f', c, p, s, h => h c p s (Nat.le_refl _)
  | .re t :: k, f, f', c, p, s, h => by
    simp only [btK]
    refine flatMap_congr_mem _ _ _ (fun e he => btK_congr k f f' _ _ _ (fun c1 q r hr => h c1 q r ?_))
    have := parses_rest_le t c p s e he; omega
  | .close i q :: k, f, f', c, p, s, h => by simp only [btK]; exact btK_congr k f f' _ _ _ h

theorem btK_len {β : Type} (f : Caps → Nat → Bytes → List β)
    (hf : ∀ c c' q r, (f c q r).length = (f c' q r).length) :
    ∀ (st st' : List Item), st.map Item.shape = st'.map Item.shape →
      ∀ (c c' : Caps) (p : Nat) (s : Bytes), (btK st f c p s).length = (btK st' f c' p s).length
  | [], [], _, c, c', p, s => hf c c' p s
  | [], _ :: _, h, _, _, _, _ => by simp at h
  | _ :: _, [], h, _, _, _, _ => by simp at h
  | .re t :: k, .re t' :: k', h, c, c', p, s => by
    simp only [List.map_cons, List.cons.injEq, Item.shape, CapShape.re.injEq] at h
    obtain ⟨rfl, hk⟩ := h
    simp only [btK, List.length_flatMap]
    have e1 : ∀ c0 : Caps, (t.parses c0 p s).map (fun e => (btK k f e.1 e.2.1 e.2.2).length) =
        ((t.parses c0 p s).map proj).map (fun q => (btK k f [] q.1 q.2).length) := by
      intro c0; rw [List.map_map]
      exact List.map_congr_left (fun e _ => btK_len f hf k k rfl _ _ _ _)
    have e2 : ∀ c0 : Caps, (t.parses c0 p s).map (fun e => (btK k' f e.1 e.2.1 e.2.2).length) =
        ((t.parses c0 p s).map proj).map (fun q => (btK k f [] q.1 q.2).length) := by
      intro c0; rw [List.map_map]
      exact List.map_congr_left (fun e _ => (btK_len f hf k k' hk _ _ _ _).symm)
    rw [e1, e2, parses_proj t c c']
  | .re _ :: _, .close _ _ :: _, h, _, _, _, _ => by simp [Item.shape] at h
  | .close _ _ :: _, .re _ :: _, h, _, _, _, _ => by simp [Item.shape] at h
  | .close i q :: k, .close i' q' :: k', h, c, c', p, s => by
    simp only [List.map_cons, List.cons.injEq, Item.shape, CapShape.close.injEq] at h
    simp only [btK]
    exact btK_len f hf k k' h.2 _ _ _ _

/-! ## Threads against PCRE's order -/

/-- What a thread contributes at position `p` with input `s` left, then `f`. -/
def evK {β : Type} (f : Caps → Nat → Bytes → List β) (p : Nat) (s : Bytes) : CapTh → List β
  | .fin c => f c p s
  | .wait x st c =>
    match s with
    | [] => []
    | b :: s' => if x.mem b then btK st f c (p + 1) s' else []

theorem btK_single_re {β : Type} (t : TRe) (f : Caps → Nat → Bytes → List β) (c : Caps) (p : Nat)
    (s : Bytes) : btK [.re t] f c p s = (t.parses c p s).flatMap fun e => f e.1 e.2.1 e.2.2 := by
  simp only [btK]

/-- **The threads of a term are its ways in PCRE's order**, whatever follows. -/
theorem expT_spec {β : Type} : ∀ (t : TRe) (c : Caps) (p : Nat) (s : Bytes) (f : Caps → Nat → Bytes → List β),
    (t.parses c p s).flatMap (fun e => f e.1 e.2.1 e.2.2) = (expT t c p).flatMap (evK f p s) := by
  intro t
  induction t with
  | none => intro c p s f; simp [TRe.parses, expT]
  | eps => intro c p s f; simp [TRe.parses, expT, evK]
  | cls k =>
    intro c p s f
    cases s with
    | nil => simp [TRe.parses, expT, evK]
    | cons x s' =>
      by_cases hx : k.mem x = true <;> simp [TRe.parses, expT, evK, hx, btK]
  | seq a b iha ihb =>
    intro c p s f
    simp only [TRe.parses, List.flatMap_assoc, expT]
    rw [iha c p s (fun c' q r => (b.parses c' q r).flatMap fun e => f e.1 e.2.1 e.2.2)]
    refine flatMap_congr_fun _ _ _ (fun ev => ?_)
    cases ev with
    | wait x st c' =>
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      cases s with
      | nil => rfl
      | cons y s' =>
        simp only [evK]
        split
        · rw [btK_append]
          exact btK_congr st _ _ _ _ _ (fun c q r _ => btK_single_re b f c q r)
        · rfl
    | fin c' => simp only [evK]; exact ihb c' p s f
  | alt a b sw iha ihb =>
    intro c p s f
    cases sw <;> simp only [TRe.parses, expT, Bool.false_eq_true, if_false, if_true, List.flatMap_append,
      iha c p s f, ihb c p s f]
  | group i a iha =>
    intro c p s f
    simp only [TRe.parses, expT, List.flatMap_map]
    rw [iha c p s (fun c' q r => f (capPut c' i p q) q r)]
    refine flatMap_congr_fun _ _ _ (fun ev => ?_)
    cases ev with
    | wait x st c' =>
      cases s with
      | nil => rfl
      | cons y s' =>
        simp only [CapTh.closeAt, evK]
        split
        · rw [btK_append]; rfl
        · rfl
    | fin c' => rfl
  | star a g iha =>
    intro c p s f
    rw [parses_star]
    have hmore : ((a.parses c p s).flatMap (fun e =>
          if e.2.2.length < s.length then (TRe.star a g).parses e.1 e.2.1 e.2.2 else [e])).flatMap
          (fun e => f e.1 e.2.1 e.2.2) =
        ((expT a c p).map (CapTh.push (.re (.star a g)))).flatMap (evK f p s) := by
      rw [List.flatMap_assoc]
      have : ∀ e : Caps × Nat × Bytes, (if e.2.2.length < s.length then (TRe.star a g).parses e.1 e.2.1 e.2.2
            else [e]).flatMap (fun e => f e.1 e.2.1 e.2.2) =
          (fun c' q r => if r.length < s.length then
            ((TRe.star a g).parses c' q r).flatMap (fun e => f e.1 e.2.1 e.2.2) else f c' q r) e.1 e.2.1 e.2.2 := by
        intro e
        by_cases hl : e.2.2.length < s.length
        · simp only [if_pos hl]
        · simp only [if_neg hl, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [flatMap_congr_fun _ _ _ this, iha c p s (fun c' q r => if r.length < s.length then
            ((TRe.star a g).parses c' q r).flatMap (fun e => f e.1 e.2.1 e.2.2) else f c' q r),
        List.flatMap_map]
      refine flatMap_congr_fun _ _ _ (fun ev => ?_)
      cases ev with
      | wait x st c' =>
        cases s with
        | nil => rfl
        | cons y s' =>
          simp only [CapTh.push, evK]
          split
          · rw [btK_append]
            refine btK_congr st _ _ _ _ _ (fun c q r hr => ?_)
            simp only [List.length_cons]
            rw [if_pos (by omega), btK_single_re]
          · rfl
      | fin c' => simp [CapTh.push, evK]
    cases g
    · simp only [Bool.false_eq_true, if_false, expT]
      rw [List.flatMap_cons, List.flatMap_cons, hmore]; rfl
    · simp only [if_true, expT]
      rw [List.flatMap_append, List.flatMap_append, hmore]; rfl

/-- **The threads of a stack are its ways in PCRE's order.** -/
theorem expS_spec {β : Type} (f : Caps → Nat → Bytes → List β) :
    ∀ (st : List Item) (c : Caps) (p : Nat) (s : Bytes),
      btK st f c p s = (expS st c p).flatMap (evK f p s)
  | [], c, p, s => by simp [btK, expS, evK]
  | .re t :: k, c, p, s => by
    simp only [btK, expS, List.flatMap_assoc]
    rw [expT_spec t c p s (btK k f)]
    refine flatMap_congr_fun _ _ _ (fun ev => ?_)
    cases ev with
    | wait x st c' =>
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      cases s with
      | nil => rfl
      | cons y s' => simp only [evK]; split <;> simp [btK_append]
    | fin c' => simp only [evK]; exact expS_spec f k c' p s
  | .close i q :: k, c, p, s => by simp only [btK, expS]; exact expS_spec f k _ p s

/-! ## The machine -/

/-- A whole-input match: only when nothing is left. -/
def fullF (c : Caps) (_p : Nat) (s : Bytes) : List Caps :=
  match s with
  | [] => [c]
  | _ :: _ => []

/-- The whole-input matches of the threads `es` at position `p` with `s` left, in order. -/
def vmRes (es : List CapTh) (p : Nat) (s : Bytes) : List Caps := es.flatMap (evK fullF p s)

theorem vmRes_step (es : List CapTh) (p : Nat) (b : UInt8) (s : Bytes) :
    vmRes es p (b :: s) = vmRes (es.flatMap (stepEv b p)) (p + 1) s := by
  simp only [vmRes, List.flatMap_assoc]
  refine flatMap_congr_fun _ _ _ (fun ev => ?_)
  cases ev with
  | fin c => simp [evK, stepEv, fullF]
  | wait x st c =>
    simp only [evK, stepEv]
    split
    · exact expS_spec fullF st c (p + 1) s
    · rfl

theorem vmRes_end (es : List CapTh) (p : Nat) : (vmRes es p []).head? = es.findSome? CapTh.finCaps := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    cases e with
    | fin c => simp [vmRes, evK, fullF, CapTh.finCaps, List.findSome?_cons]
    | wait x st c =>
      simp only [vmRes, List.flatMap_cons, evK, List.nil_append] at ih ⊢; simp [ih, CapTh.finCaps, List.findSome?_cons]

theorem key_len (p : Nat) (s : Bytes) (e e' : CapTh) (h : e.key = e'.key) :
    (evK fullF p s e).length = (evK fullF p s e').length := by
  cases e with
  | fin c =>
    cases e' with
    | fin c' => cases s <;> simp [evK, fullF]
    | wait _ _ _ => simp [CapTh.key] at h
  | wait x st c =>
    cases e' with
    | fin _ => simp [CapTh.key] at h
    | wait x' st' c' =>
      simp only [CapTh.key, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, hst⟩ := h
      cases s with
      | nil => rfl
      | cons b s' =>
        simp only [evK]
        split
        · exact btK_len fullF (fun c c' q r => by cases r <;> rfl) st st' hst c c' (p + 1) s'
        · rfl

theorem dedupeGo_head (p : Nat) (s : Bytes) : ∀ (es : List CapTh) (seen : List (Option (CClass × List CapShape))),
    (∀ k ∈ seen, ∀ e : CapTh, e.key = k → evK fullF p s e = []) →
    ((dedupeGo seen es).flatMap (evK fullF p s)).head? = (es.flatMap (evK fullF p s)).head?
  | [], _, _ => rfl
  | e :: es, seen, h => by
    simp only [dedupeGo]
    split
    · rename_i hin
      rw [List.flatMap_cons, h _ hin e rfl, List.nil_append]
      exact dedupeGo_head p s es seen h
    · simp only [List.flatMap_cons]
      cases hF : evK fullF p s e with
      | cons y ys => simp
      | nil =>
        simp only [List.nil_append]
        refine dedupeGo_head p s es _ (fun k hk e' he' => ?_)
        rcases List.mem_cons.mp hk with rfl | hk
        · have := key_len p s e' e he'
          rw [hF] at this
          exact List.eq_nil_of_length_eq_zero this
        · exact h k hk e' he'

theorem dedupe_head (p : Nat) (s : Bytes) (es : List CapTh) :
    (vmRes (dedupe es) p s).head? = (vmRes es p s).head? :=
  dedupeGo_head p s es [] (fun k hk => by simp at hk)

theorem vmRun_spec : ∀ (s : Bytes) (es : List CapTh) (p : Nat), vmRun es p s = (vmRes es p s).head?
  | [], es, p => by rw [vmRes_end]; rfl
  | b :: s, es, p => by
    rw [vmRun, vmRun_spec s, dedupe_head, vmRes_step]

/-- The machine's answer is the first whole-input way of the program in PCRE's order. -/
theorem capMatch_eq_parses (P : CapProg) (w : Bytes) :
    capMatch P w = ((P.prog.parses (capsInit P) 0 w).flatMap fun e => fullF e.1 e.2.1 e.2.2).head? := by
  unfold capMatch
  rw [vmRun_spec, dedupe_head, vmRes, ← expS_spec fullF [.re P.prog] (capsInit P) 0 w, btK_single_re]

/-! ## The program's ways are nginx's search order -/

theorem altsT_parses : ∀ (ts : List TRe) (c : Caps) (p : Nat) (s : Bytes),
    (altsT ts).parses c p s = ts.flatMap fun t => t.parses c p s
  | [], c, p, s => by simp [altsT, TRe.parses]
  | t :: ts, c, p, s => by
    simp only [altsT, TRe.parses, Bool.false_eq_true, if_false, List.flatMap_cons, altsT_parses ts]

theorem capNl_nat : ∀ n, n < 256 → CClass.mem ⟨false, [rng 10 10]⟩ n.toUInt8 = (n.toUInt8 == 10) := by
  decide +kernel

theorem capNl_mem (x : UInt8) : CClass.mem ⟨false, [rng 10 10]⟩ x = (x == 10) :=
  u8_forall (P := fun x => CClass.mem ⟨false, [rng 10 10]⟩ x = (x == 10)) capNl_nat x

theorem any_mem (x : UInt8) : CClass.mem { neg := true, ranges := [] } x = true := by
  simp [CClass.mem]

theorem parses_eps (c : Caps) (p : Nat) (s : Bytes) : TRe.eps.parses c p s = [(c, p, s)] := by
  rw [TRe.parses]
theorem parses_cls_nil (k : CClass) (c : Caps) (p : Nat) : (TRe.cls k).parses c p [] = [] := by
  rw [TRe.parses]
theorem parses_cls_cons (k : CClass) (c : Caps) (p : Nat) (x : UInt8) (s : Bytes) :
    (TRe.cls k).parses c p (x :: s) = if k.mem x then [(c, p + 1, s)] else [] := by
  rw [TRe.parses]
theorem parses_seq (a b : TRe) (c : Caps) (p : Nat) (s : Bytes) :
    (TRe.seq a b).parses c p s = (a.parses c p s).flatMap fun e => b.parses e.1 e.2.1 e.2.2 := by
  rw [TRe.parses]
theorem parses_alt (a b : TRe) (sw : Bool) (c : Caps) (p : Nat) (s : Bytes) :
    (TRe.alt a b sw).parses c p s =
      if sw then b.parses c p s ++ a.parses c p s else a.parses c p s ++ b.parses c p s := by
  rw [TRe.parses]
theorem parses_any_nil (c : Caps) (p : Nat) : anyT.parses c p [] = [] := parses_cls_nil _ _ _
theorem parses_any_cons (c : Caps) (p : Nat) (x : UInt8) (s : Bytes) :
    anyT.parses c p (x :: s) = [(c, p + 1, s)] := by
  rw [anyT, parses_cls_cons, if_pos (any_mem x)]

theorem starAny_full : ∀ (r : Bytes) (c : Caps) (q : Nat),
    ((TRe.star anyT true).parses c q r).flatMap (fun e => fullF e.1 e.2.1 e.2.2) = [c]
  | [], c, q => by
    rw [parses_star]
    simp only [if_true, parses_any_nil, List.flatMap_nil, List.nil_append, List.flatMap_cons,
      List.append_nil, fullF]
  | x :: r, c, q => by
    have h := starAny_full r c (q + 1)
    rw [parses_star]
    simp only [if_true, parses_any_cons, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.length_cons, Nat.lt_succ_self, ↓reduceIte, List.flatMap_append, h]
    simp [fullF]

theorem end_full (dollar : Bool) (c : Caps) (q : Nat) (r : Bytes) :
    ((if dollar then dollarT else .star anyT true).parses c q r).flatMap (fun e => fullF e.1 e.2.1 e.2.2) =
      if endOk dollar r then [c] else [] := by
  cases dollar
  · simp only [Bool.false_eq_true, if_false, starAny_full, endOk, Bool.not_false, Bool.true_or, if_true]
  · simp only [if_true, dollarT, parses_alt, Bool.false_eq_true, if_false, parses_eps, List.flatMap_append,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, endOk, Bool.not_true, Bool.false_or]
    cases r with
    | nil => simp [fullF, parses_cls_nil]
    | cons x r =>
      rw [parses_cls_cons, capNl_mem]
      by_cases hx : x = 10
      · subst hx; cases r <;> simp [fullF]
      · have : (x == 10) = false := by simpa using hx
        simp [this, hx, fullF]

theorem prog_full (a : CapAlt) (c : Caps) (q : Nat) (s : Bytes) :
    (a.prog.parses c q s).flatMap (fun e => fullF e.1 e.2.1 e.2.2) =
      ((TRe.group 0 a.body).parses c q s).flatMap fun e => if endOk a.dollar e.2.2 then [e.1] else [] := by
  rw [CapAlt.prog, parses_seq, List.flatMap_assoc]
  exact flatMap_congr_fun _ _ _ (fun e => end_full a.dollar e.1 e.2.1 e.2.2)

theorem lazyAny {β : Type} : ∀ (r : Bytes) (c : Caps) (q : Nat) (G : Caps × Nat × Bytes → List β),
    ((TRe.star anyT false).parses c q r).flatMap G =
      (List.range (r.length + 1)).flatMap fun j => G (c, j + q, r.drop j)
  | [], c, q, G => by
    rw [parses_star]; simp [parses_any_nil]
  | x :: r, c, q, G => by
    have h := lazyAny r c (q + 1) G
    rw [parses_star]
    simp only [Bool.false_eq_true, if_false, parses_any_cons, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.length_cons, Nat.lt_succ_self, ↓reduceIte, h]
    conv => rhs; rw [List.range_succ_eq_map]
    rw [List.flatMap_cons, List.flatMap_map]
    simp only [Nat.zero_add, List.drop_zero, List.drop_succ_cons]
    congr 1
    refine flatMap_congr_fun _ _ _ (fun j => ?_)
    have : j + (q + 1) = j + 1 + q := by omega
    simp only [this, Nat.succ_eq_add_one]

theorem pcreAt_eq (P : CapProg) (w : Bytes) (i : Nat) (alts : List CapAlt)
    (hf : alts = P.alts.filter (fun a => i == 0 || !a.anch)) :
    ((altsT (alts.map CapAlt.prog)).parses (capsInit P) i (w.drop i)).flatMap
      (fun e => fullF e.1 e.2.1 e.2.2) = pcreAt P w i := by
  rw [altsT_parses, List.flatMap_map, List.flatMap_assoc, pcreAt, ← hf]
  exact flatMap_congr_fun _ _ _ (fun a => prog_full a _ _ _)

/-- **The program's whole-input ways, in PCRE's order, are nginx's matches in search order.** -/
theorem prog_full_eq (P : CapProg) (w : Bytes) :
    (P.prog.parses (capsInit P) 0 w).flatMap (fun e => fullF e.1 e.2.1 e.2.2) = pcreMatches P w := by
  rw [CapProg.prog, parses_alt]
  simp only [Bool.false_eq_true, if_false, List.flatMap_append]
  have h0 := pcreAt_eq P w 0 P.alts (by symm; simp [List.filter_eq_self])
  rw [List.drop_zero] at h0
  rw [h0, pcreMatches, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
  congr 1
  cases w with
  | nil => simp [parses_seq, parses_any_nil]
  | cons x w' =>
    rw [parses_seq, parses_any_cons, List.flatMap_cons, List.flatMap_nil, List.append_nil, parses_seq,
      List.flatMap_assoc, Nat.zero_add]
    have hl := lazyAny w' (capsInit P) 1 (fun e =>
      ((altsT ((P.alts.filter fun a => !a.anch).map CapAlt.prog)).parses e.1 e.2.1 e.2.2).flatMap
        (fun e => fullF e.1 e.2.1 e.2.2))
    rw [hl, List.length_cons]
    refine flatMap_congr_fun _ _ _ (fun j => ?_)
    exact pcreAt_eq P (x :: w') (j + 1) (P.alts.filter fun a => !a.anch) (by simp)

/-- **The machine returns nginx's captures**: the first match in PCRE's search order. -/
theorem capMatch_eq_pcreFirst (P : CapProg) (w : Bytes) : capMatch P w = pcreFirst P w := by
  rw [capMatch_eq_parses, prog_full_eq]; rfl

end LeanNginx.Proofs
