import LeanNginx.Limit
/-! Lemmas for `LeanNginx/SpecLimit.lean`: the zone tables of `limit_req`/`limit_conn` (a put for
one key leaves every other key's state alone, except a state that no longer matters), their size
bound, and the leaky-bucket invariant. -/

namespace LeanNginx.Proofs
open LeanNginx

/- `keySet` multiplies by a 64-bit constant: a definitional unfolding of it (e.g. `rfl` deciding
`keySet … = i`) never ends. Proofs only use its bound `keySet_lt`. -/
attribute [local irreducible] keySet

/-! ## Lists of (key, state) -/

theorem lookup_filter_ne {α : Type} (x y : ClientAddr) : ∀ b : Bucket α,
    (b.filter (·.1 != x)).lookup y = if y = x then none else b.lookup y
  | [] => by simp
  | (k, v) :: b => by
    have ih := lookup_filter_ne x y b
    by_cases hk : k = x
    · subst hk
      simp only [List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, ih,
        List.lookup_cons]
      by_cases hy : y = k
      · simp [hy]
      · simp only [hy, ↓reduceIte]
        have : (y == k) = false := by simpa using hy
        simp [this]
    · have hb : (k != x) = true := by simpa using hk
      simp only [List.filter_cons, hb, ↓reduceIte, List.lookup_cons, ih]
      by_cases hy : y = k
      · subst hy; simp [hk]
      · have : (y == k) = false := by simpa using hy
        simp [this]

theorem lookup_isSome_mem {α : Type} (k : ClientAddr) : ∀ b : Bucket α,
    (b.lookup k).isSome = true → ∃ v, (k, v) ∈ b
  | [] => by simp
  | (k', v') :: b => by
    intro h
    by_cases hk : k = k'
    · subst hk; exact ⟨v', List.mem_cons_self⟩
    · have : (k == k') = false := by simpa using hk
      simp only [List.lookup_cons, this] at h
      obtain ⟨v, hv⟩ := lookup_isSome_mem k b h
      exact ⟨v, List.mem_cons_of_mem _ hv⟩

theorem filter_length_lt {β : Type} (p : β → Bool) : ∀ (b : List β) (x : β), x ∈ b → p x = false →
    (b.filter p).length < b.length
  | [], _, h, _ => by simp at h
  | y :: b, x, hm, hp => by
    simp only [List.filter_cons, List.length_cons]
    rcases List.mem_cons.mp hm with e | e
    · subst e; simp only [hp, Bool.false_eq_true, ↓reduceIte]
      exact Nat.lt_succ_of_le (List.length_filter_le _ _)
    · have := filter_length_lt p b x e hp
      by_cases hy : p y = true
      · simp only [hy, ↓reduceIte, List.length_cons]; omega
      · simp only [hy, Bool.false_eq_true, ↓reduceIte]; omega

theorem lookup_mem {α : Type} (k : ClientAddr) : ∀ (b : Bucket α) (v : α), b.lookup k = some v → (k, v) ∈ b
  | [], _, h => by simp at h
  | (k', v') :: b, v, h => by
    by_cases hk : k = k'
    · subst hk; simp at h; subst h; exact List.mem_cons_self
    · have : (k == k') = false := by simpa using hk
      simp only [List.lookup_cons, this] at h
      exact List.mem_cons_of_mem _ (lookup_mem k b v h)

/-- After a put, the key has the new state. -/
theorem bucketPut_self {α : Type} (drop : α → Bool) (k : ClientAddr) (v : α) (b b' : Bucket α)
    (h : bucketPut drop k v b = some b') : b'.lookup k = some v := by
  unfold bucketPut at h
  split at h
  · cases h; simp
  · split at h
    · cases h; simp
    · split at h
      · cases h; simp
      · cases h

/-- After a put for `k`, another key keeps its state, unless that state was one `drop` allows to
drop and it was dropped. -/
theorem bucketPut_other {α : Type} (drop : α → Bool) (k k' : ClientAddr) (v : α) (b b' : Bucket α)
    (h : bucketPut drop k v b = some b') (hk : k' ≠ k) :
    b'.lookup k' = b.lookup k' ∨ (∃ n, b.lookup k' = some n ∧ drop n = true ∧ b'.lookup k' = none) := by
  have hne : (k' == k) = false := by simpa using hk
  unfold bucketPut at h
  split at h
  · cases h; left; simp only [List.lookup_cons, hne]; rw [lookup_filter_ne]; simp [hk]
  · split at h
    · cases h; left; simp [List.lookup_cons, hne]
    · split at h
      · rename_i victim hv
        cases h
        simp only [List.lookup_cons, hne]
        rw [lookup_filter_ne]
        by_cases hvk : k' = victim.1
        · right
          have hp := List.find?_some hv
          simp only [hvk, ↓reduceIte]
          cases hl : b.lookup victim.1 with
          | none => simp [hl] at hp
          | some n => simp [hl] at hp; refine ⟨n, rfl, hp, ?_⟩; simp
        · left; simp [hvk]
      · cases h

/-- A put keeps a list within `zoneWays` states. -/
theorem bucketPut_length {α : Type} (drop : α → Bool) (k : ClientAddr) (v : α) (b b' : Bucket α)
    (h : bucketPut drop k v b = some b') (hb : b.length ≤ zoneWays) : b'.length ≤ zoneWays := by
  unfold bucketPut at h
  split at h
  · rename_i hs
    cases h
    obtain ⟨w, hw⟩ := lookup_isSome_mem k b hs
    have := filter_length_lt (·.1 != k) b (k, w) hw (by simp)
    simp only [List.length_cons]; omega
  · split at h
    · cases h; simp only [List.length_cons]; omega
    · split at h
      · rename_i victim hv
        cases h
        have := filter_length_lt (fun e => e.1 != victim.1) b victim (List.mem_of_find?_eq_some hv) (by simp)
        simp only [List.length_cons]; omega
      · cases h

/-! ## Tables -/

theorem keySet_lt (seed n : Nat) (k : ClientAddr) (h : 0 < n) : keySet seed n k < n := by
  unfold keySet
  have : max 1 n = n := by omega
  rw [this]; exact Nat.mod_lt _ h

theorem table_put_eq {α : Type} (t t' : Table α) (seed : Nat) (drop : α → Bool) (k : ClientAddr) (v : α)
    (h : t.put seed drop k v = some t') :
    ∃ b', bucketPut drop k v (t.bucket seed k) = some b' ∧
      t' = t.setIfInBounds (keySet seed t.size k) (b', t.floor seed k) := by
  unfold Table.put at h
  cases hb : bucketPut drop k v (t.bucket seed k) with
  | none => rw [hb] at h; cases h
  | some b' => rw [hb] at h; cases h; exact ⟨b', rfl, rfl⟩

theorem table_put_size {α : Type} (t t' : Table α) (seed : Nat) (drop : α → Bool) (k : ClientAddr) (v : α)
    (h : t.put seed drop k v = some t') : t'.size = t.size := by
  obtain ⟨b', _, rfl⟩ := table_put_eq t t' seed drop k v h
  simp

theorem table_slot_set {α : Type} (t : Table α) (seed : Nat) (i : Nat) (x : Bucket α × Option α)
    (k : ClientAddr) (hi : i < t.size) :
    Table.slot (t.setIfInBounds i x) seed k = if keySet seed t.size k = i then x else t.slot seed k := by
  unfold Table.slot
  rw [Array.size_setIfInBounds, Array.getElem?_setIfInBounds]
  by_cases he : i = keySet seed t.size k
  · subst he; simp [hi]
  · have : keySet seed t.size k ≠ i := fun e => he e.symm
    simp [he, this]

theorem bucket_slot {α : Type} (t : Table α) (seed : Nat) (k : ClientAddr) :
    t.bucket seed k = (t.slot seed k).1 := by
  unfold Table.bucket Table.slot
  cases t[keySet seed t.size k]? <;> rfl

theorem floor_slot {α : Type} (t : Table α) (seed : Nat) (k : ClientAddr) :
    t.floor seed k = (t.slot seed k).2 := by
  unfold Table.floor Table.slot
  cases t[keySet seed t.size k]? <;> rfl

theorem table_bucket_set {α : Type} (t : Table α) (seed : Nat) (i : Nat) (x : Bucket α × Option α)
    (k : ClientAddr) (hi : i < t.size) :
    Table.bucket (t.setIfInBounds i x) seed k = if keySet seed t.size k = i then x.1 else t.bucket seed k := by
  rw [bucket_slot, bucket_slot, table_slot_set t seed i x k hi]
  by_cases hc : keySet seed t.size k = i
  · rw [ite_cond_eq_true _ _ (eq_true hc), ite_cond_eq_true _ _ (eq_true hc)]
  · rw [ite_cond_eq_false _ _ (eq_false hc), ite_cond_eq_false _ _ (eq_false hc)]

theorem table_floor_set {α : Type} (t : Table α) (seed : Nat) (i : Nat) (x : Bucket α × Option α)
    (k : ClientAddr) (hi : i < t.size) :
    Table.floor (t.setIfInBounds i x) seed k = if keySet seed t.size k = i then x.2 else t.floor seed k := by
  rw [floor_slot, floor_slot, table_slot_set t seed i x k hi]
  by_cases hc : keySet seed t.size k = i
  · rw [ite_cond_eq_true _ _ (eq_true hc), ite_cond_eq_true _ _ (eq_true hc)]
  · rw [ite_cond_eq_false _ _ (eq_false hc), ite_cond_eq_false _ _ (eq_false hc)]

/-- Keys of one list share its debt. -/
theorem floor_same {α : Type} (t : Table α) (seed : Nat) (k k' : ClientAddr)
    (he : keySet seed t.size k' = keySet seed t.size k) : t.floor seed k' = t.floor seed k := by
  unfold Table.floor; rw [he]

theorem bucket_same {α : Type} (t : Table α) (seed : Nat) (k k' : ClientAddr)
    (he : keySet seed t.size k' = keySet seed t.size k) : t.bucket seed k' = t.bucket seed k := by
  unfold Table.bucket; rw [he]

theorem table_put_self {α : Type} (t t' : Table α) (seed : Nat) (drop : α → Bool) (k : ClientAddr) (v : α)
    (hs : 0 < t.size) (h : t.put seed drop k v = some t') : t'.lookup seed k = some v := by
  obtain ⟨b', hb, rfl⟩ := table_put_eq t t' seed drop k v h
  unfold Table.lookup
  rw [table_bucket_set _ _ _ _ _ (keySet_lt _ _ _ hs)]
  simp only [↓reduceIte]
  exact bucketPut_self drop k v _ b' hb

/-- A put leaves every debt as it was. -/
theorem table_put_floor {α : Type} (t t' : Table α) (seed : Nat) (drop : α → Bool) (k k' : ClientAddr)
    (v : α) (hs : 0 < t.size) (h : t.put seed drop k v = some t') : t'.floor seed k' = t.floor seed k' := by
  obtain ⟨b', hb, rfl⟩ := table_put_eq t t' seed drop k v h
  rw [table_floor_set _ _ _ _ _ (keySet_lt _ _ _ hs)]
  split
  · rename_i he; exact (floor_same t seed k k' he).symm
  · rfl

theorem table_put_other {α : Type} (t t' : Table α) (seed : Nat) (drop : α → Bool) (k k' : ClientAddr)
    (v : α) (hs : 0 < t.size) (h : t.put seed drop k v = some t') (hk : k' ≠ k) :
    t'.lookup seed k' = t.lookup seed k' ∨
      (∃ n, t.lookup seed k' = some n ∧ drop n = true ∧ t'.lookup seed k' = none) := by
  obtain ⟨b', hb, rfl⟩ := table_put_eq t t' seed drop k v h
  unfold Table.lookup
  rw [table_bucket_set _ _ _ _ _ (keySet_lt _ _ _ hs)]
  by_cases he : keySet seed t.size k' = keySet seed t.size k
  · simp only [he, ↓reduceIte]
    rw [bucket_same t seed k k' he]
    exact bucketPut_other drop k k' v _ b' hb hk
  · left; simp [he]

theorem table_set_other {α : Type} (t : Table α) (seed : Nat) (k k' : ClientAddr) (x : Bucket α × Option α)
    (hs : 0 < t.size) (hb : ∀ k'', k'' ≠ k → x.1.lookup k'' = (t.bucket seed k).lookup k'') (hk : k' ≠ k) :
    Table.lookup (t.setIfInBounds (keySet seed t.size k) x) seed k' = t.lookup seed k' := by
  unfold Table.lookup
  rw [table_bucket_set _ _ _ _ _ (keySet_lt _ _ _ hs)]
  by_cases he : keySet seed t.size k' = keySet seed t.size k
  · simp only [he, ↓reduceIte]
    rw [hb k' hk, bucket_same t seed k k' he]
  · simp [he]

/-- Every list of a table keeps at most `zoneWays` states (and its one debt). -/
def Table.Bounded {α : Type} (t : Table α) : Prop := ∀ x ∈ t, x.1.length ≤ zoneWays

theorem slot_mem_table {α : Type} (t : Table α) (seed : Nat) (k : ClientAddr) (hs : 0 < t.size) :
    t.slot seed k ∈ t := by
  unfold Table.slot
  have hi := keySet_lt seed t.size k hs
  rw [Array.getElem?_eq_getElem hi]
  exact Array.getElem_mem hi

theorem bucket_bounded {α : Type} (t : Table α) (seed : Nat) (k : ClientAddr) (hs : 0 < t.size)
    (hb : Table.Bounded t) : (t.bucket seed k).length ≤ zoneWays := by
  rw [bucket_slot]; exact hb _ (slot_mem_table t seed k hs)

theorem table_put_bounded {α : Type} (t t' : Table α) (seed : Nat) (drop : α → Bool) (k : ClientAddr)
    (v : α) (hs : 0 < t.size) (h : t.put seed drop k v = some t') (hb : Table.Bounded t) :
    Table.Bounded t' := by
  obtain ⟨b', hp, rfl⟩ := table_put_eq t t' seed drop k v h
  intro x hx
  rcases Array.mem_or_eq_of_mem_setIfInBounds hx with hx | hx
  · exact hb x hx
  · subst hx
    exact bucketPut_length drop k v _ b' hp (bucket_bounded t seed k hs hb)

/-! ## Eviction -/

/-- Dropping a list's last pair changes a key's state only when that pair was the key's one. -/
theorem lookup_dropLast {α : Type} (k' : ClientAddr) : ∀ b : Bucket α,
    b.dropLast.lookup k' = b.lookup k' ∨
      (b.dropLast.lookup k' = none ∧ ∃ e, b.getLast? = some e ∧ b.lookup k' = some e.2)
  | [] => .inl rfl
  | [(a, w)] => by
    by_cases h : k' = a
    · right; subst h; simp [List.lookup_cons]
    · left
      have : (k' == a) = false := by simpa using h
      simp [List.lookup_cons, this]
  | (a, w) :: y :: rest => by
    have ih := lookup_dropLast k' (y :: rest)
    have hd : ((a, w) :: y :: rest).dropLast = (a, w) :: (y :: rest).dropLast := rfl
    have hl : ((a, w) :: y :: rest).getLast? = (y :: rest).getLast? := by simp [List.getLast?_cons]
    rw [hd, hl]
    by_cases h : k' = a
    · left; subst h; simp [List.lookup_cons]
    · have : (k' == a) = false := by simpa using h
      simp only [List.lookup_cons, this]
      exact ih

theorem putEvict_size {α : Type} (t : Table α) (seed : Nat) (drop : α → Bool) (merge : Option α → α → α)
    (k : ClientAddr) (v : α) : (t.putEvict seed drop merge k v).size = t.size := by
  unfold Table.putEvict
  split
  · rename_i t' h; exact table_put_size _ _ _ _ _ _ h
  · simp

theorem putEvict_self {α : Type} (t : Table α) (seed : Nat) (drop : α → Bool) (merge : Option α → α → α)
    (k : ClientAddr) (v : α) (hs : 0 < t.size) : (t.putEvict seed drop merge k v).lookup seed k = some v := by
  unfold Table.putEvict
  split
  · rename_i t' h; exact table_put_self _ _ _ _ _ _ hs h
  · unfold Table.lookup
    rw [table_bucket_set _ _ _ _ _ (keySet_lt _ _ _ hs)]
    simp

/-- After a put with eviction, a debt is the old one or a merge. -/
theorem putEvict_floor {α : Type} (t : Table α) (seed : Nat) (drop : α → Bool) (merge : Option α → α → α)
    (k k' : ClientAddr) (v : α) (hs : 0 < t.size) :
    (t.putEvict seed drop merge k v).floor seed k' = t.floor seed k' ∨
      ∃ fl x, (t.putEvict seed drop merge k v).floor seed k' = some (merge fl x) := by
  unfold Table.putEvict
  split
  · rename_i t' h; exact .inl (table_put_floor _ _ _ _ _ _ _ hs h)
  · rw [table_floor_set _ _ _ _ _ (keySet_lt _ _ _ hs)]
    split
    · rename_i he
      dsimp only
      split
      · rename_i e _; exact .inr ⟨_, _, rfl⟩
      · exact .inl (floor_same t seed k k' he).symm
    · exact .inl rfl

/-- After a put with eviction for `k`, another key keeps its state and debt; or its state was one
`drop` allowed to drop and was dropped (the debt unchanged); or its list evicted its last pair
`e` (the least recently written), the debt became `merge` of the old debt and `e`'s state, and the
key kept its state or was that pair. -/
theorem putEvict_other {α : Type} (t : Table α) (seed : Nat) (drop : α → Bool) (merge : Option α → α → α)
    (k k' : ClientAddr) (v : α) (hs : 0 < t.size) (hk : k' ≠ k) :
    ((t.putEvict seed drop merge k v).lookup seed k' = t.lookup seed k' ∧
      (t.putEvict seed drop merge k v).floor seed k' = t.floor seed k') ∨
    (∃ n, t.lookup seed k' = some n ∧ drop n = true ∧ (t.putEvict seed drop merge k v).lookup seed k' = none ∧
      (t.putEvict seed drop merge k v).floor seed k' = t.floor seed k') ∨
    (∃ e : ClientAddr × α, (t.putEvict seed drop merge k v).floor seed k' = some (merge (t.floor seed k') e.2) ∧
      ((t.putEvict seed drop merge k v).lookup seed k' = t.lookup seed k' ∨
        ((t.putEvict seed drop merge k v).lookup seed k' = none ∧ t.lookup seed k' = some e.2))) := by
  unfold Table.putEvict
  split
  · rename_i t' h
    have hf := table_put_floor _ _ _ _ _ k' _ hs h
    rcases table_put_other _ _ _ _ _ k' _ hs h hk with he | ⟨n, ho, hd, hn⟩
    · exact .inl ⟨he, hf⟩
    · exact .inr (.inl ⟨n, ho, hd, hn, hf⟩)
  · have hi := keySet_lt seed t.size k hs
    by_cases he : keySet seed t.size k' = keySet seed t.size k
    · have hne : (k' == k) = false := by simpa using hk
      have hb := bucket_same t seed k k' he
      have hfl := floor_same t seed k k' he
      unfold Table.lookup
      rw [table_bucket_set _ _ _ _ _ hi, table_floor_set _ _ _ _ _ hi]
      simp only [he, ↓reduceIte, List.lookup_cons, hne, hb, hfl]
      cases hl : (t.bucket seed k).getLast? with
      | none =>
        left
        have : t.bucket seed k = [] := List.getLast?_eq_none_iff.mp hl
        simp [this]
      | some e =>
        right; right
        refine ⟨e, rfl, ?_⟩
        rcases lookup_dropLast k' (t.bucket seed k) with h1 | ⟨h1, e', he', h2⟩
        · exact .inl h1
        · rw [hl] at he'; cases he'
          exact .inr ⟨h1, h2⟩
    · left
      unfold Table.lookup
      rw [table_bucket_set _ _ _ _ _ hi, table_floor_set _ _ _ _ _ hi]
      simp [he]

theorem putEvict_bounded {α : Type} (t : Table α) (seed : Nat) (drop : α → Bool) (merge : Option α → α → α)
    (k : ClientAddr) (v : α) (hs : 0 < t.size) (hb : Table.Bounded t) :
    Table.Bounded (t.putEvict seed drop merge k v) := by
  unfold Table.putEvict
  split
  · rename_i t' h; exact table_put_bounded _ _ _ _ _ _ hs h hb
  · intro x hx
    rcases Array.mem_or_eq_of_mem_setIfInBounds hx with hx | hx
    · exact hb x hx
    · subst hx
      have h1 := bucket_bounded t seed k hs hb
      simp only [List.length_cons, List.length_dropLast]
      have : 1 ≤ zoneWays := by decide
      omega

/-- **Eviction is of the least recently written state.** When `k`'s list has no place (`put`
fails), the list becomes `k`'s new pair followed by the old list without its last pair, and the
debt becomes `merge` of the old debt and that last pair's state. Every put places its key first,
so the last pair is the one written least recently. -/
theorem putEvict_full {α : Type} (t : Table α) (seed : Nat) (drop : α → Bool) (merge : Option α → α → α)
    (k : ClientAddr) (v : α) (hs : 0 < t.size) (hn : t.put seed drop k v = none) (e : ClientAddr × α)
    (hl : (t.bucket seed k).getLast? = some e) :
    (t.putEvict seed drop merge k v).bucket seed k = (k, v) :: (t.bucket seed k).dropLast ∧
    (t.putEvict seed drop merge k v).floor seed k = some (merge (t.floor seed k) e.2) := by
  unfold Table.putEvict
  rw [hn]
  simp only
  rw [table_bucket_set _ _ _ _ _ (keySet_lt _ _ _ hs), table_floor_set _ _ _ _ _ (keySet_lt _ _ _ hs)]
  simp [hl]

/-- Every put (with or without eviction) places its key first in its list. -/
theorem putEvict_head {α : Type} (t : Table α) (seed : Nat) (drop : α → Bool) (merge : Option α → α → α)
    (k : ClientAddr) (v : α) (hs : 0 < t.size) :
    ((t.putEvict seed drop merge k v).bucket seed k).head? = some (k, v) := by
  unfold Table.putEvict
  split
  · rename_i t' h
    obtain ⟨b', hb, rfl⟩ := table_put_eq t t' seed drop k v h
    rw [table_bucket_set _ _ _ _ _ (keySet_lt _ _ _ hs)]
    simp only [↓reduceIte]
    unfold bucketPut at hb
    split at hb
    · cases hb; rfl
    · split at hb
      · cases hb; rfl
      · split at hb
        · cases hb; rfl
        · cases hb
  · rw [table_bucket_set _ _ _ _ _ (keySet_lt _ _ _ hs)]
    simp

end LeanNginx.Proofs

namespace LeanNginx

/-! ## Arrivals at one `limit_req` zone (for the specs) -/

/-- A request arriving at a zone: its time (ms, the shell's monotonic clock), its key, the `burst`
of the `limit_req` line that applies, and whether the request's other zones let it through too
(only then is this zone's decision written, `limitDecide`). -/
structure Arrival where
  time : Nat
  key : ClientAddr
  burst : Nat
  others : Bool := true
  deriving Repr, DecidableEq, Inhabited

/-- One arrival: the zone's new table and whether the request was let through (and counted). -/
def zoneStep (rate seed : Nat) (t : Table ReqNode) (a : Arrival) : Table ReqNode × Bool :=
  if a.others then
    match reqTry rate seed t a.key a.time a.burst with
    | some (_, t') => (t', true)
    | none => (t, false)
  else (t, false)

/-- A sequence of arrivals, each with the zone's decision. -/
def zoneRun (rate seed : Nat) : Table ReqNode → List Arrival → List (Arrival × Bool)
  | _, [] => []
  | t, a :: as => (a, (zoneStep rate seed t a).2) :: zoneRun rate seed (zoneStep rate seed t a).1 as

/-- The requests of key `k` let through at a time in `[t0, t1]`. -/
def letThrough (k : ClientAddr) (t0 t1 : Nat) (r : List (Arrival × Bool)) : Nat :=
  (r.filter fun p => p.2 && p.1.key == k && decide (t0 ≤ p.1.time) && decide (p.1.time ≤ t1)).length

end LeanNginx

namespace LeanNginx.Proofs

theorem reqTry_some (rate seed : Nat) (t t' : Table ReqNode) (k : ClientAddr) (now b e : Nat)
    (h : reqTry rate seed t k now b = some (e, t')) :
    e = reqLevel rate now (t.eff seed k) ∧ e ≤ b * 1000 ∧
      t' = t.putEvict seed (reqStale rate now) (reqMerge rate now) k (reqNodeAfter now e (t.eff seed k)) := by
  unfold reqTry at h
  dsimp only at h
  split at h
  · rename_i hle
    cases h; exact ⟨rfl, hle, rfl⟩
  · cases h

theorem zoneStep_cases (rate seed : Nat) (t : Table ReqNode) (a : Arrival) :
    ((zoneStep rate seed t a).2 = false ∧ (zoneStep rate seed t a).1 = t) ∨
    ((zoneStep rate seed t a).2 = true ∧ ∃ e, reqTry rate seed t a.key a.time a.burst = some (e, (zoneStep rate seed t a).1)) := by
  unfold zoneStep
  split
  · split
    · rename_i e t' h; right; exact ⟨rfl, e, h⟩
    · left; exact ⟨rfl, rfl⟩
  · left; exact ⟨rfl, rfl⟩

theorem letThrough_cons (k : ClientAddr) (t0 t1 : Nat) (a : Arrival) (ok : Bool) (r : List (Arrival × Bool)) :
    letThrough k t0 t1 ((a, ok) :: r) =
      (if ok && a.key == k && decide (t0 ≤ a.time) && decide (a.time ≤ t1) then 1 else 0) +
        letThrough k t0 t1 r := by
  unfold letThrough
  simp only [List.filter_cons]
  split <;> simp [Nat.add_comm]

theorem letThrough_after (rate seed : Nat) (k : ClientAddr) (t0 t1 : Nat) :
    ∀ (as : List Arrival) (t : Table ReqNode), (∀ a ∈ as, t1 < a.time) →
      letThrough k t0 t1 (zoneRun rate seed t as) = 0
  | [], _, _ => rfl
  | a :: as, t, h => by
    simp only [zoneRun]
    rw [letThrough_cons, letThrough_after rate seed k t0 t1 as _ (fun b hb => h b (List.mem_cons_of_mem _ hb))]
    have := h a List.mem_cons_self
    have : decide (a.time ≤ t1) = false := by simp; omega
    simp [this]

/-- What the bucket invariant says about key `k`'s state, once `n ≥ 1` of its requests were let
through in the window, the first at `a1`: a state's level is at least what `n` requests minus the
leak since `a1` leave; without a state, the leak since `a1` already covers `n` requests. -/
def NodeInv (rate n a1 cur : Nat) : Option ReqNode → Prop
  | some nd => a1 ≤ nd.last ∧ 1000000 * n ≤ 1000 * nd.excess + rate * (nd.last - a1) + 1000000
  | none => 1000000 * n ≤ rate * (cur - a1)

/-- The invariant on the state key `k` starts from (its own or its list's debt): the node form for
it, or the stateless form (the debt only ever adds to a bucket). -/
def BucketInv (rate : Nat) (o : Option ReqNode) (n a1 cur : Nat) : Prop :=
  n = 0 ∨ (a1 ≤ cur ∧ (NodeInv rate n a1 cur o ∨ NodeInv rate n a1 cur none))

def ReqLastOk (o : Option ReqNode) (cur : Nat) : Prop := ∀ nd, o = some nd → nd.last ≤ cur

theorem reqNodeAfter_last (now e : Nat) (o : Option ReqNode) (h : ReqLastOk o now) :
    (reqNodeAfter now e o).last = now := by
  cases o with
  | none => rfl
  | some nd =>
    have := h nd rfl
    simp only [reqNodeAfter]
    split <;> omega

theorem mul_sub_split (r a b c : Nat) (h1 : a ≤ b) (h2 : b ≤ c) : r * (c - a) = r * (c - b) + r * (b - a) := by
  rw [← Nat.mul_add]; congr 1; omega

/-- A request of `k` let through at `now` keeps the invariant with one more request counted. -/
theorem inv_accept_own (rate n a1 cur now e : Nat) (o : Option ReqNode) (hn : 1 ≤ n) (hcur : cur ≤ now)
    (hlast : ReqLastOk o cur) (hinv : a1 ≤ cur ∧ NodeInv rate n a1 cur o) (he : e = reqLevel rate now o) :
    a1 ≤ now ∧ NodeInv rate (n + 1) a1 now (some (reqNodeAfter now e o)) := by
  have hl := reqNodeAfter_last now e o (fun nd h => Nat.le_trans (hlast nd h) hcur)
  refine ⟨Nat.le_trans hinv.1 hcur, ?_⟩
  simp only [NodeInv, hl]
  refine ⟨Nat.le_trans hinv.1 hcur, ?_⟩
  cases o with
  | none =>
    have h2 : 1000000 * n ≤ rate * (cur - a1) := hinv.2
    have h3 : rate * (cur - a1) ≤ rate * (now - a1) := Nat.mul_le_mul_left _ (by omega)
    have : (reqNodeAfter now e none).excess = e := rfl
    omega
  | some nd =>
    obtain ⟨ha, h2⟩ : a1 ≤ nd.last ∧ 1000000 * n ≤ 1000 * nd.excess + rate * (nd.last - a1) + 1000000 := hinv.2
    have hlc := hlast nd rfl
    have hx : (reqNodeAfter now e (some nd)).excess = e := rfl
    rw [hx, he]
    simp only [reqLevel, leak]
    have hsplit := mul_sub_split rate a1 nd.last now ha (by omega)
    have hdiv := Nat.div_mul_le_self (rate * (now - nd.last)) 1000
    omega

theorem inv_accept (rate n a1 cur now e : Nat) (o : Option ReqNode) (hn : 1 ≤ n) (hcur : cur ≤ now)
    (hlast : ReqLastOk o cur) (hinv : a1 ≤ cur ∧ (NodeInv rate n a1 cur o ∨ NodeInv rate n a1 cur none))
    (he : e = reqLevel rate now o) :
    a1 ≤ now ∧ NodeInv rate (n + 1) a1 now (some (reqNodeAfter now e o)) := by
  rcases hinv.2 with hi | hi
  · exact inv_accept_own rate n a1 cur now e o hn hcur hlast ⟨hinv.1, hi⟩ he
  · have hl := reqNodeAfter_last now e o (fun nd h => Nat.le_trans (hlast nd h) hcur)
    refine ⟨Nat.le_trans hinv.1 hcur, ?_⟩
    simp only [NodeInv, hl]
    refine ⟨Nat.le_trans hinv.1 hcur, ?_⟩
    have h2 : 1000000 * n ≤ rate * (cur - a1) := hi
    have h3 : rate * (cur - a1) ≤ rate * (now - a1) := Nat.mul_le_mul_left _ (by omega)
    omega

/-- A state dropped as stale at `now` leaves the invariant in its stateless form. -/
theorem inv_evict (rate n a1 cur now : Nat) (nd : ReqNode) (hcur : cur ≤ now)
    (hinv : a1 ≤ cur ∧ NodeInv rate n a1 cur (some nd)) (hst : reqStale rate now nd = true) :
    a1 ≤ now ∧ NodeInv rate n a1 now none := by
  obtain ⟨hac, ha, h2⟩ := hinv
  refine ⟨by omega, ?_⟩
  simp only [NodeInv]
  have hst' : nd.excess + 1000 ≤ rate * (now - nd.last) / 1000 := by
    simp only [reqStale, leak] at hst; exact of_decide_eq_true hst
  have hdiv := Nat.div_mul_le_self (rate * (now - nd.last)) 1000
  by_cases hln : nd.last ≤ now
  · have hsplit := mul_sub_split rate a1 nd.last now ha hln
    omega
  · have : now - nd.last = 0 := by omega
    rw [this] at hst'; simp at hst'

theorem nodeInv_mono (rate n a1 cur now : Nat) (o : Option ReqNode) (hcur : cur ≤ now)
    (hi : NodeInv rate n a1 cur o) : NodeInv rate n a1 now o := by
  cases o with
  | some nd => exact hi
  | none =>
    simp only [NodeInv] at hi ⊢
    exact Nat.le_trans hi (Nat.mul_le_mul_left _ (by omega))

theorem inv_mono (rate n a1 cur now : Nat) (o : Option ReqNode) (hcur : cur ≤ now)
    (hinv : BucketInv rate o n a1 cur) : BucketInv rate o n a1 now := by
  rcases hinv with h | ⟨hac, hi⟩
  · exact Or.inl h
  · right; refine ⟨by omega, ?_⟩
    rcases hi with hi | hi
    · exact .inl (nodeInv_mono rate n a1 cur now o hcur hi)
    · exact .inr (nodeInv_mono rate n a1 cur now none hcur hi)

/-- A state replaced at `now` by one with at least what is left of it keeps the invariant. -/
theorem inv_drain (rate n a1 cur now : Nat) (nd m : ReqNode) (hcur : cur ≤ now) (hl : nd.last ≤ cur)
    (hi : NodeInv rate n a1 cur (some nd)) (hm : drained rate now nd ≤ m.excess) (hml : m.last = now) :
    NodeInv rate n a1 now (some m) := by
  obtain ⟨ha, h2⟩ : a1 ≤ nd.last ∧ 1000000 * n ≤ 1000 * nd.excess + rate * (nd.last - a1) + 1000000 := hi
  simp only [NodeInv, hml]
  refine ⟨by omega, ?_⟩
  have hsplit := mul_sub_split rate a1 nd.last now ha (by omega)
  have hdiv := Nat.div_mul_le_self (rate * (now - nd.last)) 1000
  simp only [drained, leak] at hm
  omega

/-- How the state a key starts from may change when another key is let through: not at all; or
its own state was stale and dropped; or it became a state written at `now` holding at least what
is left of the old one. Each keeps the invariant. -/
theorem inv_other (rate n a1 cur now : Nat) (o o' : Option ReqNode) (hcur : cur ≤ now)
    (hlast : ReqLastOk o cur)
    (h : o' = o ∨ (∃ nd, o = some nd ∧ reqStale rate now nd = true) ∨
      (∃ m, o' = some m ∧ m.last = now ∧ ∀ nd, o = some nd → drained rate now nd ≤ m.excess))
    (hinv : BucketInv rate o n a1 cur) : BucketInv rate o' n a1 now := by
  rcases h with rfl | ⟨nd, rfl, hst⟩ | ⟨m, rfl, hml, hm⟩
  · exact inv_mono rate n a1 cur now _ hcur hinv
  · rcases hinv with h0 | ⟨hac, hi | hi⟩
    · exact .inl h0
    · exact .inr ⟨(inv_evict rate n a1 cur now nd hcur ⟨hac, hi⟩ hst).1,
        .inr (inv_evict rate n a1 cur now nd hcur ⟨hac, hi⟩ hst).2⟩
    · exact .inr ⟨by omega, .inr (nodeInv_mono rate n a1 cur now none hcur hi)⟩
  · rcases hinv with h0 | ⟨hac, hi | hi⟩
    · exact .inl h0
    · cases o with
      | none => exact .inr ⟨by omega, .inr (nodeInv_mono rate n a1 cur now none hcur hi)⟩
      | some nd =>
        exact .inr ⟨by omega, .inl (inv_drain rate n a1 cur now nd m hcur (hlast nd rfl) hi (hm nd rfl) hml)⟩
    · exact .inr ⟨by omega, .inr (nodeInv_mono rate n a1 cur now none hcur hi)⟩

theorem reqMerge_last (rate now : Nat) (fl : Option ReqNode) (x : ReqNode) :
    (reqMerge rate now fl x).last = now := rfl

theorem lastOk_eff (t : Table ReqNode) (seed : Nat) (k : ClientAddr) (cur : Nat)
    (h1 : ReqLastOk (t.lookup seed k) cur) (h2 : ReqLastOk (t.floor seed k) cur) :
    ReqLastOk (t.eff seed k) cur := by
  intro nd h
  unfold Table.eff at h
  cases hl : t.lookup seed k with
  | some x => rw [hl] at h; simp at h; subst h; exact h1 _ hl
  | none => rw [hl] at h; simp at h; exact h2 _ h

/-- For a `limit_req` table: how another key's starting state changes when `k` is let through
(`inv_other`'s three cases), and its own state and its list's debt stay written at or before `now`. -/
theorem reqPut_other (rate now seed : Nat) (t : Table ReqNode) (k k' : ClientAddr) (v : ReqNode)
    (hs : 0 < t.size) (hk : k' ≠ k) :
    let t' := t.putEvict seed (reqStale rate now) (reqMerge rate now) k v
    (t'.eff seed k' = t.eff seed k' ∨ (∃ nd, t.eff seed k' = some nd ∧ reqStale rate now nd = true) ∨
      (∃ m, t'.eff seed k' = some m ∧ m.last = now ∧ ∀ nd, t.eff seed k' = some nd → drained rate now nd ≤ m.excess)) ∧
    (t'.lookup seed k' = t.lookup seed k' ∨ t'.lookup seed k' = none) ∧
    (t'.floor seed k' = t.floor seed k' ∨ ∃ m, t'.floor seed k' = some m ∧ m.last = now) := by
  intro t'
  rcases putEvict_other t seed (reqStale rate now) (reqMerge rate now) k k' v hs hk with
    ⟨h1, h2⟩ | ⟨n, ho, hd, h1, h2⟩ | ⟨e, h2, h1 | ⟨h1, ho⟩⟩
  · refine ⟨.inl ?_, .inl h1, .inl h2⟩
    unfold Table.eff; rw [h1, h2]
  · refine ⟨.inr (.inl ⟨n, ?_, hd⟩), .inr h1, .inl h2⟩
    unfold Table.eff; rw [ho]; rfl
  · refine ⟨?_, .inl h1, .inr ⟨_, h2, rfl⟩⟩
    cases hl : t.lookup seed k' with
    | some x => left; unfold Table.eff; rw [h1, hl]; rfl
    | none =>
      right; right
      refine ⟨reqMerge rate now (t.floor seed k') e.2, ?_, rfl, ?_⟩
      · unfold Table.eff; rw [h1, hl, h2]; rfl
      · intro nd hnd
        unfold Table.eff at hnd; rw [hl] at hnd; simp at hnd
        simp only [reqMerge, hnd, Option.map_some, Option.getD_some]
        omega
  · refine ⟨.inr (.inr ⟨reqMerge rate now (t.floor seed k') e.2, ?_, rfl, ?_⟩), .inr h1,
      .inr ⟨_, h2, rfl⟩⟩
    · unfold Table.eff; rw [h1, h2]; rfl
    · intro nd hnd
      unfold Table.eff at hnd; rw [ho] at hnd; simp at hnd; subst hnd
      simp only [reqMerge]
      omega

theorem eff_of_lookup (t : Table ReqNode) (seed : Nat) (k : ClientAddr) (x : ReqNode)
    (h : t.lookup seed k = some x) : t.eff seed k = some x := by
  unfold Table.eff; rw [h]; rfl

/-- **The bucket invariant over a run**: if the requests of `k` counted so far (`n`, the first at
`a1`) satisfy the bound, all of them counted in the window satisfy it. -/
theorem bucket_run (rate seed : Nat) (k : ClientAddr) (t0 t1 B : Nat) :
    ∀ (as : List Arrival) (t : Table ReqNode) (n a1 cur : Nat),
      0 < t.size →
      List.Pairwise (fun a b => a.time ≤ b.time) as →
      (∀ a ∈ as, cur ≤ a.time) →
      (∀ a ∈ as, a.key = k → a.burst ≤ B) →
      ReqLastOk (t.lookup seed k) cur →
      ReqLastOk (t.floor seed k) cur →
      BucketInv rate (t.eff seed k) n a1 cur →
      (n = 0 ∨ (t0 ≤ a1 ∧ cur ≤ t1 ∧ 1000000 * n ≤ rate * (t1 - t0) + 1000000 * (B + 1))) →
      1000000 * (n + letThrough k t0 t1 (zoneRun rate seed t as)) ≤
        rate * (t1 - t0) + 1000000 * (B + 1)
  | [], t, n, a1, cur, _, _, _, _, _, _, _, hb => by
    simp only [zoneRun, letThrough, List.filter_nil, List.length_nil, Nat.add_zero]
    rcases hb with h | h
    · subst h; simp
    · exact h.2.2
  | a :: as, t, n, a1, cur, hs, hsort, hcur, hB, hlast, hfl, hinv, hb => by
    have hcura := hcur a List.mem_cons_self
    have hsort' := List.pairwise_cons.mp hsort
    have hrest : ∀ b ∈ as, a.time ≤ b.time := hsort'.1
    have hB' : ∀ b ∈ as, b.key = k → b.burst ≤ B := fun b hb => hB b (List.mem_cons_of_mem _ hb)
    have heffl : ReqLastOk (t.eff seed k) cur := lastOk_eff t seed k cur hlast hfl
    simp only [zoneRun]
    rw [letThrough_cons]
    -- after the window: nothing more is counted
    by_cases hafter : t1 < a.time
    · rw [letThrough_after rate seed k t0 t1 as _ (fun b hb => Nat.lt_of_lt_of_le hafter (hrest b hb))]
      have : decide (a.time ≤ t1) = false := by simp; omega
      simp only [this, Bool.and_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      rcases hb with h | h
      · subst h; simp
      · exact h.2.2
    have hle1 : a.time ≤ t1 := by omega
    rcases zoneStep_cases rate seed t a with ⟨hok, ht⟩ | ⟨hok, e, hr⟩
    · -- refused or vetoed: the table is unchanged
      rw [hok, ht]
      simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      apply bucket_run rate seed k t0 t1 B as t n a1 a.time hs hsort'.2 hrest hB'
        (fun nd h => Nat.le_trans (hlast nd h) hcura) (fun nd h => Nat.le_trans (hfl nd h) hcura)
        (inv_mono rate n a1 cur a.time _ hcura hinv)
      rcases hb with h | h
      · exact Or.inl h
      · exact Or.inr ⟨h.1, hle1, h.2.2⟩
    · obtain ⟨he, hbe, hput⟩ := reqTry_some rate seed t _ a.key a.time a.burst e hr
      have hs' : 0 < (zoneStep rate seed t a).1.size := by rw [hput, putEvict_size]; exact hs
      have hfl' : ReqLastOk ((zoneStep rate seed t a).1.floor seed k) a.time := by
        rw [hput]
        rcases putEvict_floor t seed (reqStale rate a.time) (reqMerge rate a.time) a.key k
          (reqNodeAfter a.time e (t.eff seed a.key)) hs with h | ⟨fl, x, h⟩
        · rw [h]; exact fun nd h => Nat.le_trans (hfl nd h) hcura
        · rw [h]; intro nd hnd; cases hnd; exact Nat.le_refl _
      rw [hok]
      by_cases hk : a.key = k
      · -- a request of `k` let through
        have hself := putEvict_self t seed (reqStale rate a.time) (reqMerge rate a.time) a.key
          (reqNodeAfter a.time e (t.eff seed a.key)) hs
        rw [← hput, hk] at hself
        rw [hk] at he
        have hbB : a.burst ≤ B := hB a List.mem_cons_self hk
        have hlastA : ReqLastOk (t.eff seed k) a.time := fun nd h => Nat.le_trans (heffl nd h) hcura
        have hnl := reqNodeAfter_last a.time e (t.eff seed k) hlastA
        have heff' := eff_of_lookup _ seed k _ hself
        have hlast' : ReqLastOk ((zoneStep rate seed t a).1.lookup seed k) a.time := by
          rw [hself]; intro nd h; cases h; exact Nat.le_of_eq hnl
        by_cases hin : t0 ≤ a.time
        · have hc : (true && a.key == k && decide (t0 ≤ a.time) && decide (a.time ≤ t1)) = true := by
            simp [hk, hin, hle1]
          simp only [hc, ↓reduceIte]
          -- n + 1 counted; first in the window when n = 0
          have key : BucketInv rate ((zoneStep rate seed t a).1.eff seed k) (n + 1)
              (if n = 0 then a.time else a1) a.time ∧
              (t0 ≤ (if n = 0 then a.time else a1) ∧ a.time ≤ t1 ∧
                1000000 * (n + 1) ≤ rate * (t1 - t0) + 1000000 * (B + 1)) := by
            rw [heff']
            by_cases hn0 : n = 0
            · subst hn0
              simp only [↓reduceIte]
              refine ⟨Or.inr ⟨Nat.le_refl _, .inl ?_⟩, hin, hle1, ?_⟩
              · simp only [NodeInv, hnl]; omega
              · omega
            · simp only [hn0, ↓reduceIte]
              rcases hinv with h0 | hi
              · exact absurd h0 hn0
              have hb2 : t0 ≤ a1 ∧ cur ≤ t1 ∧ _ := hb.resolve_left hn0
              obtain ⟨ha1, hni⟩ := inv_accept rate n a1 cur a.time e _ (by omega) hcura heffl hi he
              refine ⟨Or.inr ⟨ha1, .inl hni⟩, hb2.1, hle1, ?_⟩
              simp only [NodeInv, hnl] at hni
              have hw : rate * (a.time - a1) ≤ rate * (t1 - t0) := Nat.mul_le_mul_left _ (by omega)
              have hx : (reqNodeAfter a.time e (t.eff seed k)).excess = e := by
                cases t.eff seed k <;> rfl
              rw [hx] at hni
              have : 1000 * e ≤ 1000 * (B * 1000) := Nat.mul_le_mul_left _ (Nat.le_trans hbe (Nat.mul_le_mul_right _ hbB))
              omega
          have := bucket_run rate seed k t0 t1 B as _ (n + 1) _ a.time hs' hsort'.2 hrest hB'
            hlast' hfl' key.1 (Or.inr key.2)
          have e1 : n + letThrough k t0 t1 (zoneRun rate seed (zoneStep rate seed t a).fst as) + 1 =
              n + 1 + letThrough k t0 t1 (zoneRun rate seed (zoneStep rate seed t a).fst as) := by omega
          rw [Nat.add_comm 1, ← Nat.add_assoc, e1]; exact this
        · -- before the window: nothing counted, n = 0
          have hc : (true && a.key == k && decide (t0 ≤ a.time) && decide (a.time ≤ t1)) = false := by
            simp [hin]
          simp only [hc, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
          have hn0 : n = 0 := by
            rcases hb with h | h
            · exact h
            · rcases hinv with h0 | hi
              · exact h0
              · omega
          subst hn0
          exact bucket_run rate seed k t0 t1 B as _ 0 a1 a.time hs' hsort'.2 hrest hB'
            hlast' hfl' (Or.inl rfl) (Or.inl rfl)
      · -- another key let through: `k`'s starting state is kept, loses a stale state, or grows
        have hc : (true && a.key == k && decide (t0 ≤ a.time) && decide (a.time ≤ t1)) = false := by
          simp [hk]
        simp only [hc, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
        have hb' : n = 0 ∨ (t0 ≤ a1 ∧ a.time ≤ t1 ∧ 1000000 * n ≤ rate * (t1 - t0) + 1000000 * (B + 1)) := by
          rcases hb with h | h
          · exact Or.inl h
          · exact Or.inr ⟨h.1, hle1, h.2.2⟩
        obtain ⟨hE, hL, -⟩ := reqPut_other rate a.time seed t a.key k
          (reqNodeAfter a.time e (t.eff seed a.key)) hs (Ne.symm hk)
        rw [← hput] at hE hL
        apply bucket_run rate seed k t0 t1 B as _ n a1 a.time hs' hsort'.2 hrest hB'
        · rcases hL with h | h
          · rw [h]; exact fun nd h => Nat.le_trans (hlast nd h) hcura
          · rw [h]; intro nd h; cases h
        · exact hfl'
        · exact inv_other rate n a1 cur a.time _ _ hcura heffl hE hinv
        · exact hb'

end LeanNginx.Proofs

namespace LeanNginx.Proofs

/-! ## `limit_conn` counts -/

/-- The count of key `k` in a `limit_conn` table (0 without a state). -/
def connCount (seed : Nat) (t : Table Nat) (k : ClientAddr) : Nat := (t.lookup seed k).getD 0

theorem connAcquire_spec (seed : Nat) (t t' : Table Nat) (k : ClientAddr) (m : Nat) (hs : 0 < t.size)
    (h : connAcquire seed t k m = some t') :
    connCount seed t k < m ∧ connCount seed t' k = connCount seed t k + 1 ∧
      (∀ k', k' ≠ k → connCount seed t' k' = connCount seed t k') ∧ t'.size = t.size := by
  unfold connAcquire at h
  dsimp only at h
  split at h
  · rename_i hlt
    refine ⟨hlt, ?_, ?_, table_put_size _ _ _ _ _ _ h⟩
    · unfold connCount; rw [table_put_self _ _ _ _ _ _ hs h]; rfl
    · intro k' hk
      unfold connCount
      rcases table_put_other _ _ _ _ _ k' _ hs h hk with he | ⟨n, ho, hd, hn⟩
      · rw [he]
      · rw [hn, ho]; simp at hd; simp [hd]
  · cases h

theorem connAcquire_full (seed : Nat) (t : Table Nat) (k : ClientAddr) (m : Nat)
    (h : m ≤ connCount seed t k) : connAcquire seed t k m = none := by
  unfold connAcquire; unfold connCount at h
  simp only
  rw [if_neg (by omega)]

theorem connRelease_bucket (k : ClientAddr) (b : Bucket Nat) :
    ((if (b.lookup k).getD 0 ≤ 1 then b.filter (·.1 != k)
      else (k, (b.lookup k).getD 0 - 1) :: b.filter (·.1 != k)).lookup k).getD 0 = (b.lookup k).getD 0 - 1 ∧
    ∀ k'', k'' ≠ k → (if (b.lookup k).getD 0 ≤ 1 then b.filter (·.1 != k)
      else (k, (b.lookup k).getD 0 - 1) :: b.filter (·.1 != k)).lookup k'' = b.lookup k'' := by
  generalize hc : (b.lookup k).getD 0 = c
  refine ⟨?_, ?_⟩
  · by_cases h1 : c ≤ 1
    · rw [if_pos h1, lookup_filter_ne]; simp only [↓reduceIte, Option.getD_none]; omega
    · rw [if_neg h1]; simp
  · intro k'' hk''
    have hne : (k'' == k) = false := by simpa using hk''
    by_cases h1 : c ≤ 1
    · rw [if_pos h1, lookup_filter_ne]; simp [hk'']
    · rw [if_neg h1]; simp only [List.lookup_cons, hne]; rw [lookup_filter_ne]; simp [hk'']

theorem connRelease_spec (seed : Nat) (t : Table Nat) (k : ClientAddr) (hs : 0 < t.size) :
    connCount seed (connRelease seed t k) k = connCount seed t k - 1 ∧
      (∀ k', k' ≠ k → connCount seed (connRelease seed t k) k' = connCount seed t k') ∧
      (connRelease seed t k).size = t.size := by
  have hb := connRelease_bucket k (t.bucket seed k)
  have he : connRelease seed t k = t.setIfInBounds (keySet seed t.size k)
      ((if ((t.bucket seed k).lookup k).getD 0 ≤ 1 then (t.bucket seed k).filter (·.1 != k)
      else (k, ((t.bucket seed k).lookup k).getD 0 - 1) :: (t.bucket seed k).filter (·.1 != k)),
        t.floor seed k) := rfl
  rw [he]
  generalize hB : (if ((t.bucket seed k).lookup k).getD 0 ≤ 1 then (t.bucket seed k).filter (·.1 != k)
      else (k, ((t.bucket seed k).lookup k).getD 0 - 1) :: (t.bucket seed k).filter (·.1 != k)) = B at hb ⊢
  refine ⟨?_, ?_, Array.size_setIfInBounds⟩
  · unfold connCount Table.lookup
    rw [table_bucket_set _ _ _ _ _ (keySet_lt _ _ _ hs), if_pos rfl]
    exact hb.1
  · intro k' hk
    unfold connCount
    rw [table_set_other _ _ _ _ (B, t.floor seed k) hs hb.2 hk]

end LeanNginx.Proofs

namespace LeanNginx

/-! ## The shell's calls to the limiter

The shell keeps one `Limiter` behind a mutex and changes it only with `limitDecide` (a hop asks,
`Final.limit`) and `connFree` (a request holding `limit_conn` places is finished), each with the
monotonic clock read inside the mutex. `limRun` is that sequence of calls. -/

inductive LimEvent where
  | ask (key : ClientAddr) (now : Nat) (ask : LimitAsk) (rg cg : Gate)
  | free (key : ClientAddr) (now : Nat) (held : List LimitConn)
  deriving Repr, Inhabited

def LimEvent.time : LimEvent → Nat
  | .ask _ now _ _ _ => now
  | .free _ now _ => now

/-- One call: the new limiter, and for an `ask` the gates and the held list. -/
def limStep (rz : List ReqZone) (cz : List ConnZone) (lim : Limiter) : LimEvent → Limiter × Option (Gate × Gate × List LimitConn)
  | .ask k now a rg cg =>
    let r := limitDecide rz cz lim k now a rg cg
    (r.1, some (r.2.1, r.2.2.1, r.2.2.2.2))
  | .free k _ held => (connFree cz lim k held, none)

/-- The limiter after a sequence of calls. -/
def limAfter (rz : List ReqZone) (cz : List ConnZone) (lim : Limiter) : List LimEvent → Limiter
  | [] => lim
  | e :: es => limAfter rz cz (limStep rz cz lim e).1 es

/-- Whether an `ask` call applies `limit_req` zone `z`: its gate was undecided and its list names
`z`. -/
def asksReq (z : ReqZone) : LimEvent → Bool
  | .ask _ _ a rg _ => rg == .pending && (reqAskOf a.reqs z).isSome
  | .free .. => false

/-- The requests of key `k` let through by `limit_req` at a time in `[t0, t1]` among those that
applied zone `z`: the calls whose `limit_req` gate went from undecided to passed. -/
def reqPassed (rz : List ReqZone) (cz : List ConnZone) (z : ReqZone) (k : ClientAddr) (t0 t1 : Nat) :
    Limiter → List LimEvent → Nat
  | _, [] => 0
  | lim, e :: es =>
    (match e, (limStep rz cz lim e).2 with
     | .ask k' now _ _ _, some (rg', _, _) =>
       if asksReq z e && k' == k && decide (t0 ≤ now) && decide (now ≤ t1) && rg' == .passed then 1 else 0
     | _, _ => 0) + reqPassed rz cz z k t0 t1 (limStep rz cz lim e).1 es

end LeanNginx

namespace LeanNginx.Proofs

theorem optAll_get {γ : Type} : ∀ (xs : List (Option γ)) (cs : List γ), optAll xs = some cs →
    ∀ j : Nat, xs[j]? = cs[j]?.map some
  | [], cs, h, j => by simp [optAll] at h; subst h; simp
  | none :: _, _, h, _ => by simp [optAll] at h
  | some a :: r, cs, h, j => by
    simp only [optAll, Option.map_eq_some_iff] at h
    obtain ⟨cs', h1, rfl⟩ := h
    cases j with
    | zero => simp
    | succ j => simpa using optAll_get r cs' h1 j

theorem zip_map_get {α β γ : Type} (f : α × β → γ) (as : List α) (bs : List β) (j : Nat) (a : α) (b : β)
    (ha : as[j]? = some a) (hb : bs[j]? = some b) : ((as.zip bs).map f)[j]? = some (f (a, b)) := by
  have hz : (as.zip bs)[j]? = some (a, b) := by rw [List.getElem?_zip_eq_some]; exact ⟨ha, hb⟩
  rw [List.getElem?_map, hz]; rfl

theorem reqAll_some (rz : List ReqZone) (lim lim' : Limiter) (k : ClientAddr) (now d : Nat)
    (reqs : List LimitReq) (h : reqAll rz lim k now reqs = some (lim', d)) :
    lim'.seed = lim.seed ∧ lim'.conns = lim.conns ∧
      ∀ (j : Nat) (z : ReqZone) (t : Table ReqNode), rz[j]? = some z → lim.reqs[j]? = some t →
        ∃ t' dd, reqZoneTry lim.seed k now reqs z t = some (t', dd) ∧ lim'.reqs[j]? = some t' := by
  unfold reqAll at h
  split at h
  · split at h
    · rename_i res hres
      cases h
      refine ⟨rfl, rfl, ?_⟩
      intro j z t hz ht
      have hg := optAll_get _ res hres j
      rw [zip_map_get _ _ _ j z t hz ht] at hg
      cases hr : res[j]? with
      | none => rw [hr] at hg; simp at hg
      | some x =>
        rw [hr] at hg
        simp only [Option.map_some, Option.some.injEq] at hg
        refine ⟨x.1, x.2, hg, ?_⟩
        simp [List.getElem?_map, hr]
    · cases h
  · cases h

theorem reqZoneTry_unasked (seed : Nat) (k : ClientAddr) (now : Nat) (reqs : List LimitReq) (z : ReqZone)
    (t t' : Table ReqNode) (d : Nat) (ha : reqAskOf reqs z = none) (h : reqZoneTry seed k now reqs z t = some (t', d)) :
    t' = t := by
  unfold reqZoneTry at h; rw [ha] at h; cases h; rfl

theorem reqZoneTry_asked (seed : Nat) (k : ClientAddr) (now : Nat) (reqs : List LimitReq) (z : ReqZone)
    (r : LimitReq) (t t' : Table ReqNode) (d : Nat) (ha : reqAskOf reqs z = some r)
    (h : reqZoneTry seed k now reqs z t = some (t', d)) :
    ∃ e, reqTry z.rate seed t k now r.burst = some (e, t') := by
  unfold reqZoneTry at h; rw [ha] at h
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨⟨e, t2⟩, h1, h2⟩ := h
  cases h2; exact ⟨e, h1⟩

theorem connAll_some (cz : List ConnZone) (lim lim' : Limiter) (k : ClientAddr) (conns : List LimitConn)
    (h : connAll cz lim k conns = some lim') :
    lim'.seed = lim.seed ∧ lim'.reqs = lim.reqs ∧
      ∀ (j : Nat) (z : ConnZone) (t : Table Nat), cz[j]? = some z → lim.conns[j]? = some t →
        ∃ t', connZoneTry lim.seed k conns z t = some t' ∧ lim'.conns[j]? = some t' := by
  unfold connAll at h
  split at h
  · simp only [Option.map_eq_some_iff] at h
    obtain ⟨ts, hts, rfl⟩ := h
    refine ⟨rfl, rfl, ?_⟩
    intro j z t hz ht
    have hg := optAll_get _ ts hts j
    rw [zip_map_get _ _ _ j z t hz ht] at hg
    cases hr : ts[j]? with
    | none => rw [hr] at hg; simp at hg
    | some x =>
      rw [hr] at hg
      simp only [Option.map_some, Option.some.injEq] at hg
      exact ⟨x, hg, rfl⟩
  · cases h

theorem connFree_get (cz : List ConnZone) (lim : Limiter) (k : ClientAddr) (held : List LimitConn)
    (j : Nat) (z : ConnZone) (t : Table Nat) (hz : cz[j]? = some z) (ht : lim.conns[j]? = some t) :
    (connFree cz lim k held).conns[j]? = some (if (connAskOf held z).isSome then connRelease lim.seed t k else t) ∧
    (connFree cz lim k held).reqs = lim.reqs ∧ (connFree cz lim k held).seed = lim.seed := by
  refine ⟨?_, rfl, rfl⟩
  unfold connFree
  exact zip_map_get _ _ _ j z t hz ht

theorem connStage_basic (cz : List ConnZone) (k : ClientAddr) (a : LimitAsk) (cg : Gate) (l : Limiter)
    (rg' : Gate) (d : Nat) :
    let r := limitDecide.connStage cz k a cg l rg' d
    r.1.seed = l.seed ∧ r.1.reqs = l.reqs ∧ r.2.1 = rg' ∧
    ((r.1.conns = l.conns ∧ ¬ (cg = .pending ∧ r.2.2.1 = .passed) ∧ (r.2.2.1 = cg ∨ ∃ c, r.2.2.1 = .refused c)) ∨
     (cg = .pending ∧ ∃ l', connAll cz l k a.conns = some l' ∧ r.1.conns = l'.conns ∧ r.2.2.1 = .passed)) := by
  intro r
  have hr : r = limitDecide.connStage cz k a cg l rg' d := rfl
  unfold limitDecide.connStage at hr
  split at hr
  · rename_i hc
    have hcp : cg = .pending := by simp at hc; exact hc.1
    split at hr
    · rename_i l' hl
      obtain ⟨hs, hrq, -⟩ := connAll_some cz l l' k a.conns hl
      rw [hr]; exact ⟨hs, hrq, rfl, .inr ⟨hcp, l', hl, rfl, rfl⟩⟩
    · rw [hr]
      refine ⟨rfl, rfl, rfl, .inl ⟨rfl, ?_, .inr ⟨_, rfl⟩⟩⟩
      rintro ⟨_, h2⟩
      exact Gate.noConfusion h2
  · rename_i hc
    rw [hr]
    refine ⟨rfl, rfl, rfl, .inl ⟨rfl, ?_, .inl rfl⟩⟩
    rintro ⟨rfl, h2⟩
    exact Gate.noConfusion h2

/-- `limitDecide` changes the `limit_req` tables only through `reqAll`, and only when the
request's `limit_req` gate was undecided. -/
theorem limitDecide_reqs (rz : List ReqZone) (cz : List ConnZone) (lim : Limiter) (k : ClientAddr)
    (now : Nat) (a : LimitAsk) (rg cg : Gate) :
    let r := limitDecide rz cz lim k now a rg cg
    r.1.seed = lim.seed ∧
    (((rg == .pending && !a.reqs.isEmpty) = true ∧
        ((∃ d l, reqAll rz lim k now a.reqs = some (l, d) ∧ r.1.reqs = l.reqs ∧ r.2.1 = .passed) ∨
         (reqAll rz lim k now a.reqs = none ∧ r.1.reqs = lim.reqs ∧ r.2.1 = .refused a.reqStatus))) ∨
      ((rg == .pending && !a.reqs.isEmpty) = false ∧ r.1.reqs = lim.reqs ∧ r.2.1 = rg)) := by
  intro r
  have hr : r = limitDecide rz cz lim k now a rg cg := rfl
  unfold limitDecide at hr
  by_cases hp : (rg == .pending && !a.reqs.isEmpty) = true
  · rw [if_pos hp] at hr
    cases hq : reqAll rz lim k now a.reqs with
    | none =>
      rw [hq] at hr
      rw [hr]
      exact ⟨rfl, Or.inl ⟨hp, Or.inr ⟨rfl, rfl, rfl⟩⟩⟩
    | some ld =>
      obtain ⟨l, d⟩ := ld
      rw [hq] at hr
      obtain ⟨hs, _, -⟩ := reqAll_some rz lim l k now d a.reqs hq
      obtain ⟨h1, h2, h3, -⟩ := connStage_basic cz k a cg l .passed d
      rw [hr]
      exact ⟨h1.trans hs, Or.inl ⟨hp, Or.inl ⟨d, l, rfl, h2, h3⟩⟩⟩
  · have hp' : (rg == .pending && !a.reqs.isEmpty) = false := by simpa using hp
    rw [if_neg hp] at hr
    obtain ⟨h1, h2, h3, -⟩ := connStage_basic cz k a cg lim rg 0
    rw [hr]
    exact ⟨h1, Or.inr ⟨hp', h2, h3⟩⟩

end LeanNginx.Proofs

namespace LeanNginx

/-- The arrivals at `limit_req` zone `z` in a sequence of calls: one per `ask` that applies `z`,
with the burst of its line, and whether all the request's zones let it through. -/
def zoneArr (rz : List ReqZone) (cz : List ConnZone) (z : ReqZone) : Limiter → List LimEvent → List Arrival
  | _, [] => []
  | lim, e :: es =>
    let rest := zoneArr rz cz z (limStep rz cz lim e).1 es
    match e with
    | .ask k now a rg _ =>
      match (if rg == .pending then reqAskOf a.reqs z else none) with
      | some r => ⟨now, k, r.burst, (reqAll rz lim k now a.reqs).isSome⟩ :: rest
      | none => rest
    | .free .. => rest

end LeanNginx

namespace LeanNginx.Proofs

theorem limStep_seed (rz : List ReqZone) (cz : List ConnZone) (lim : Limiter) (e : LimEvent) :
    (limStep rz cz lim e).1.seed = lim.seed := by
  cases e with
  | ask k now a rg cg => exact (limitDecide_reqs rz cz lim k now a rg cg).1
  | free k now held => rfl

theorem reqAskOf_nonempty (reqs : List LimitReq) (z : ReqZone) (r : LimitReq) (h : reqAskOf reqs z = some r) :
    reqs.isEmpty = false := by
  cases reqs with
  | nil => simp [reqAskOf] at h
  | cons _ _ => rfl

theorem limStep_ask (rz : List ReqZone) (cz : List ConnZone) (lim : Limiter) (k : ClientAddr) (now : Nat)
    (a : LimitAsk) (rg cg : Gate) :
    limStep rz cz lim (.ask k now a rg cg) =
      ((limitDecide rz cz lim k now a rg cg).1, some ((limitDecide rz cz lim k now a rg cg).2.1,
        (limitDecide rz cz lim k now a rg cg).2.2.1, (limitDecide rz cz lim k now a rg cg).2.2.2.2)) := rfl

theorem zoneStep_true (rate seed : Nat) (t : Table ReqNode) (a : Arrival) (e : Nat) (t' : Table ReqNode)
    (ho : a.others = true) (h : reqTry rate seed t a.key a.time a.burst = some (e, t')) :
    zoneStep rate seed t a = (t', true) := by
  unfold zoneStep; rw [if_pos ho, h]

theorem zoneStep_false (rate seed : Nat) (t : Table ReqNode) (a : Arrival) (ho : a.others = false) :
    zoneStep rate seed t a = (t, false) := by
  unfold zoneStep; rw [if_neg (by rw [ho]; exact Bool.false_ne_true)]

/-- A call that applies zone `j`: its table after the call is one `zoneStep` for the call's
arrival, and the call's `limit_req` gate passed exactly when that step counted it. -/
theorem decide_zone_asked (rz : List ReqZone) (cz : List ConnZone) (lim : Limiter) (k : ClientAddr) (now : Nat)
    (a : LimitAsk) (rg cg : Gate) (j : Nat) (z : ReqZone) (t : Table ReqNode) (r : LimitReq)
    (hz : rz[j]? = some z) (ht : lim.reqs[j]? = some t) (hrg : rg = .pending) (ha : reqAskOf a.reqs z = some r) :
    (limitDecide rz cz lim k now a rg cg).1.reqs[j]? =
        some (zoneStep z.rate lim.seed t ⟨now, k, r.burst, (reqAll rz lim k now a.reqs).isSome⟩).1 ∧
      ((limitDecide rz cz lim k now a rg cg).2.1 = .passed ↔
        (zoneStep z.rate lim.seed t ⟨now, k, r.burst, (reqAll rz lim k now a.reqs).isSome⟩).2 = true) := by
  have hd := limitDecide_reqs rz cz lim k now a rg cg
  have hne := reqAskOf_nonempty _ _ _ ha
  have hp : (rg == .pending && !a.reqs.isEmpty) = true := by subst hrg; simp [hne]
  rcases hd.2 with ⟨_, hd⟩ | ⟨hf, _⟩
  · rcases hd with ⟨d, l, hq, hreqs, hg⟩ | ⟨hq, hreqs, hg⟩
    · obtain ⟨-, -, hall⟩ := reqAll_some rz lim l k now d a.reqs hq
      obtain ⟨t', dd, htry, hl⟩ := hall j z t hz ht
      obtain ⟨ee, hr⟩ := reqZoneTry_asked _ _ _ _ _ r t t' dd ha htry
      have hzs : zoneStep z.rate lim.seed t ⟨now, k, r.burst, (reqAll rz lim k now a.reqs).isSome⟩ = (t', true) :=
        zoneStep_true _ _ _ ⟨now, k, r.burst, (reqAll rz lim k now a.reqs).isSome⟩ ee t' (by rw [hq]; rfl) hr
      rw [hzs, hreqs, hl, hg]; exact ⟨rfl, iff_of_true rfl rfl⟩
    · have hzs : zoneStep z.rate lim.seed t ⟨now, k, r.burst, (reqAll rz lim k now a.reqs).isSome⟩ = (t, false) := by
        unfold zoneStep; simp only [hq, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
      rw [hzs, hreqs, ht, hg]
      exact ⟨rfl, iff_of_false (fun h => Gate.noConfusion h) Bool.false_ne_true⟩
  · rw [hp] at hf; cases hf

/-- A call that does not apply zone `j` leaves its table alone. -/
theorem decide_zone_unasked (rz : List ReqZone) (cz : List ConnZone) (lim : Limiter) (k : ClientAddr) (now : Nat)
    (a : LimitAsk) (rg cg : Gate) (j : Nat) (z : ReqZone) (t : Table ReqNode)
    (hz : rz[j]? = some z) (ht : lim.reqs[j]? = some t)
    (hq : (if rg == .pending then reqAskOf a.reqs z else none) = none) :
    (limitDecide rz cz lim k now a rg cg).1.reqs[j]? = some t := by
  have hd := limitDecide_reqs rz cz lim k now a rg cg
  rcases hd.2 with ⟨hp, hd⟩ | ⟨_, hreqs, _⟩
  · have hrg : (rg == Gate.pending) = true := by simp at hp; simp [hp.1]
    rw [if_pos hrg] at hq
    rcases hd with ⟨d, l, hqa, hreqs, _⟩ | ⟨_, hreqs, _⟩
    · obtain ⟨-, -, hall⟩ := reqAll_some rz lim l k now d a.reqs hqa
      obtain ⟨t', dd, htry, hl⟩ := hall j z t hz ht
      rw [hreqs, hl, reqZoneTry_unasked _ _ _ _ _ t t' dd hq htry]
    · rw [hreqs, ht]
  · rw [hreqs, ht]

theorem reqPassed_ask (rz : List ReqZone) (cz : List ConnZone) (z : ReqZone) (k : ClientAddr) (t0 t1 : Nat)
    (lim : Limiter) (k' : ClientAddr) (now : Nat) (a : LimitAsk) (rg cg : Gate) (es : List LimEvent) :
    reqPassed rz cz z k t0 t1 lim (.ask k' now a rg cg :: es) =
      (if asksReq z (.ask k' now a rg cg) && k' == k && decide (t0 ≤ now) && decide (now ≤ t1) &&
          (limitDecide rz cz lim k' now a rg cg).2.1 == .passed then 1 else 0) +
        reqPassed rz cz z k t0 t1 (limitDecide rz cz lim k' now a rg cg).1 es := rfl

theorem zoneArr_ask (rz : List ReqZone) (cz : List ConnZone) (z : ReqZone) (lim : Limiter) (k' : ClientAddr)
    (now : Nat) (a : LimitAsk) (rg cg : Gate) (es : List LimEvent) :
    zoneArr rz cz z lim (.ask k' now a rg cg :: es) =
      match (if rg == .pending then reqAskOf a.reqs z else none) with
      | some r => ⟨now, k', r.burst, (reqAll rz lim k' now a.reqs).isSome⟩ ::
          zoneArr rz cz z (limitDecide rz cz lim k' now a rg cg).1 es
      | none => zoneArr rz cz z (limitDecide rz cz lim k' now a rg cg).1 es := rfl

/-- Over a sequence of calls, the requests `reqPassed` counts are those `zoneRun` lets through for
the zone's arrivals. -/
theorem reqPassed_eq (rz : List ReqZone) (cz : List ConnZone) (z : ReqZone) (j : Nat) (hz : rz[j]? = some z)
    (k : ClientAddr) (t0 t1 : Nat) : ∀ (evs : List LimEvent) (lim : Limiter) (t : Table ReqNode),
      lim.reqs[j]? = some t →
      reqPassed rz cz z k t0 t1 lim evs = letThrough k t0 t1 (zoneRun z.rate lim.seed t (zoneArr rz cz z lim evs))
  | [], _, _, _ => rfl
  | e :: es, lim, t, ht => by
    have hs := limStep_seed rz cz lim e
    cases e with
    | free k' now held =>
      have := reqPassed_eq rz cz z j hz k t0 t1 es (connFree cz lim k' held) t ht
      show 0 + reqPassed rz cz z k t0 t1 (connFree cz lim k' held) es = _
      rw [Nat.zero_add]; exact this
    | ask k' now a rg cg =>
      rw [limStep_ask] at hs
      rw [reqPassed_ask, zoneArr_ask]
      cases hq : (if rg == .pending then reqAskOf a.reqs z else none) with
      | none =>
        have hz1 := decide_zone_unasked rz cz lim k' now a rg cg j z t hz ht hq
        have ih := reqPassed_eq rz cz z j hz k t0 t1 es _ t hz1
        rw [hs] at ih
        simp only
        rw [ih]
        have : asksReq z (.ask k' now a rg cg) = false := by
          simp only [asksReq]
          by_cases hr : (rg == .pending) = true
          · rw [if_pos hr] at hq; simp [hr, hq]
          · simp [hr]
        rw [this]; simp
      | some r =>
        have hrg : rg = .pending := by
          by_cases hr : (rg == .pending) = true
          · simpa using hr
          · rw [if_neg hr] at hq; cases hq
        have ha : reqAskOf a.reqs z = some r := by rw [if_pos (by simp [hrg])] at hq; exact hq
        obtain ⟨hz1, hiff⟩ := decide_zone_asked rz cz lim k' now a rg cg j z t r hz ht hrg ha
        have ih := reqPassed_eq rz cz z j hz k t0 t1 es _ _ hz1
        rw [hs] at ih
        simp only [zoneRun]
        rw [letThrough_cons, ← ih]
        have has : asksReq z (.ask k' now a rg cg) = true := by simp [asksReq, hrg, ha]
        rw [has]
        congr 1
        have hb : ((limitDecide rz cz lim k' now a rg cg).2.1 == .passed) =
            (zoneStep z.rate lim.seed t ⟨now, k', r.burst, (reqAll rz lim k' now a.reqs).isSome⟩).2 := by
          cases h2 : (zoneStep z.rate lim.seed t ⟨now, k', r.burst, (reqAll rz lim k' now a.reqs).isSome⟩).2
          · have : (limitDecide rz cz lim k' now a rg cg).2.1 ≠ .passed := fun h => by rw [hiff.mp h] at h2; cases h2
            simpa using this
          · simpa using hiff.mpr h2
        rw [hb]
        generalize (zoneStep z.rate lim.seed t ⟨now, k', r.burst, (reqAll rz lim k' now a.reqs).isSome⟩).2 = b1
        generalize (k' == k) = b2
        generalize decide (t0 ≤ now) = b3
        generalize decide (now ≤ t1) = b4
        cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> rfl

theorem mem_zoneArr (rz : List ReqZone) (cz : List ConnZone) (z : ReqZone) : ∀ (evs : List LimEvent) (lim : Limiter)
    (x : Arrival), x ∈ zoneArr rz cz z lim evs →
      ∃ a rg cg r, LimEvent.ask x.key x.time a rg cg ∈ evs ∧ reqAskOf a.reqs z = some r ∧ x.burst = r.burst
  | [], _, x, h => by simp [zoneArr] at h
  | e :: es, lim, x, h => by
    simp only [zoneArr] at h
    have tail : x ∈ zoneArr rz cz z (limStep rz cz lim e).1 es →
        ∃ a rg cg r, LimEvent.ask x.key x.time a rg cg ∈ e :: es ∧ reqAskOf a.reqs z = some r ∧ x.burst = r.burst := by
      intro hm
      obtain ⟨a, rg, cg, r, h1, h2, h3⟩ := mem_zoneArr rz cz z es _ x hm
      exact ⟨a, rg, cg, r, List.mem_cons_of_mem _ h1, h2, h3⟩
    cases e with
    | free => exact tail h
    | ask k now a rg cg =>
      simp only at h
      split at h
      · rename_i r hq
        rcases List.mem_cons.mp h with he | hm
        · subst he
          refine ⟨a, rg, cg, r, List.mem_cons_self, ?_, rfl⟩
          by_cases hr : (rg == .pending) = true
          · simpa [hr] using hq
          · simp [hr] at hq
        · exact tail hm
      · exact tail h

theorem zoneArr_sorted (rz : List ReqZone) (cz : List ConnZone) (z : ReqZone) : ∀ (evs : List LimEvent) (lim : Limiter),
    List.Pairwise (fun a b => a.time ≤ b.time) evs →
      List.Pairwise (fun a b : Arrival => a.time ≤ b.time) (zoneArr rz cz z lim evs)
  | [], _, _ => by simp [zoneArr]
  | e :: es, lim, h => by
    have h' := List.pairwise_cons.mp h
    have ih := zoneArr_sorted rz cz z es (limStep rz cz lim e).1 h'.2
    simp only [zoneArr]
    cases e with
    | free => exact ih
    | ask k now a rg cg =>
      simp only
      split
      · refine List.Pairwise.cons ?_ ih
        intro x hx
        obtain ⟨a', rg', cg', r', hm, -, -⟩ := mem_zoneArr rz cz z es _ x hx
        exact h'.1 _ hm
      · exact ih

theorem table_empty_size {α : Type} (n : Nat) : (Table.empty n : Table α).size = max 1 n := by
  simp [Table.empty]

theorem table_empty_bucket {α : Type} (n seed : Nat) (k : ClientAddr) : (Table.empty n : Table α).bucket seed k = [] := by
  rw [bucket_slot]; unfold Table.slot Table.empty
  rw [Array.getElem?_replicate]
  split <;> rfl

theorem table_empty_floor {α : Type} (n seed : Nat) (k : ClientAddr) : (Table.empty n : Table α).floor seed k = none := by
  rw [floor_slot]; unfold Table.slot Table.empty
  rw [Array.getElem?_replicate]
  split <;> rfl

theorem table_empty_lookup {α : Type} (n seed : Nat) (k : ClientAddr) : (Table.empty n : Table α).lookup seed k = none := by
  unfold Table.lookup
  rw [table_empty_bucket]
  rfl

end LeanNginx.Proofs

namespace LeanNginx.Proofs

theorem init_reqs_get (seed : Nat) (rz : List ReqZone) (cz : List ConnZone) (j : Nat) (z : ReqZone)
    (hz : rz[j]? = some z) : (Limiter.init seed rz cz).reqs[j]? = some (Table.empty z.sets) := by
  simp [Limiter.init, List.getElem?_map, hz]

theorem init_conns_get (seed : Nat) (rz : List ReqZone) (cz : List ConnZone) (j : Nat) (z : ConnZone)
    (hz : cz[j]? = some z) : (Limiter.init seed rz cz).conns[j]? = some (Table.empty z.sets) := by
  simp [Limiter.init, List.getElem?_map, hz]

/-- **The leaky-bucket bound over the shell's calls.** From a fresh limiter, for any sequence of
calls in clock order, the requests of key `k` that `limit_req` lets through in zone `z` at times
in `[t0, t1]` number at most `rate · (t1 − t0) + burst + 1` (`rate` in requests per ms here:
`z.rate / 10^6`), when every line naming `z` for `k` has a burst of at most `B`. -/
theorem limRun_req_bound (seed : Nat) (rz : List ReqZone) (cz : List ConnZone) (j : Nat) (z : ReqZone)
    (hz : rz[j]? = some z) (evs : List LimEvent) (k : ClientAddr) (t0 t1 B : Nat)
    (hsort : List.Pairwise (fun a b => a.time ≤ b.time) evs)
    (hB : ∀ now a rg cg r, LimEvent.ask k now a rg cg ∈ evs → reqAskOf a.reqs z = some r → r.burst ≤ B) :
    1000000 * reqPassed rz cz z k t0 t1 (Limiter.init seed rz cz) evs ≤
      z.rate * (t1 - t0) + 1000000 * (B + 1) := by
  rw [reqPassed_eq rz cz z j hz k t0 t1 evs _ _ (init_reqs_get seed rz cz j z hz)]
  have := bucket_run z.rate seed k t0 t1 B (zoneArr rz cz z (Limiter.init seed rz cz) evs)
    (Table.empty z.sets) 0 0 0 (by rw [table_empty_size]; omega) (zoneArr_sorted rz cz z evs _ hsort)
    (fun _ _ => Nat.zero_le _)
    (by
      intro x hx hk
      obtain ⟨a, rg, cg, r, hm, ha, hb⟩ := mem_zoneArr rz cz z evs _ x hx
      rw [hk] at hm; rw [hb]; exact hB _ a rg cg r hm ha)
    (by intro nd h; rw [table_empty_lookup] at h; cases h)
    (by intro nd h; rw [table_empty_floor] at h; cases h)
    (Or.inl rfl) (Or.inl rfl)
  simpa [Limiter.init] using this

/-! ### `limit_conn` over the shell's calls -/

theorem limitDecide_conns (rz : List ReqZone) (cz : List ConnZone) (lim : Limiter) (k : ClientAddr)
    (now : Nat) (a : LimitAsk) (rg cg : Gate) :
    let r := limitDecide rz cz lim k now a rg cg
    (r.1.conns = lim.conns ∧ ¬ (cg = .pending ∧ r.2.2.1 = .passed)) ∨
    (cg = .pending ∧ ∃ l1 l, l1.seed = lim.seed ∧ l1.conns = lim.conns ∧
      connAll cz l1 k a.conns = some l ∧ r.1.conns = l.conns ∧ r.2.2.1 = .passed) := by
  intro r
  have hr : r = limitDecide rz cz lim k now a rg cg := rfl
  have stage : ∀ (l1 : Limiter) (rg' : Gate) (d : Nat), l1.seed = lim.seed → l1.conns = lim.conns →
      r = limitDecide.connStage cz k a cg l1 rg' d →
      (r.1.conns = lim.conns ∧ ¬ (cg = .pending ∧ r.2.2.1 = .passed)) ∨
      (cg = .pending ∧ ∃ l1 l, l1.seed = lim.seed ∧ l1.conns = lim.conns ∧
        connAll cz l1 k a.conns = some l ∧ r.1.conns = l.conns ∧ r.2.2.1 = .passed) := by
    intro l1 rg' d hs hc h
    obtain ⟨_, _, _, hst⟩ := connStage_basic cz k a cg l1 rg' d
    rw [← h] at hst
    rcases hst with ⟨hcs, hnp, _⟩ | ⟨hcp, l', hl, hcs, hg⟩
    · exact .inl ⟨hcs.trans hc, hnp⟩
    · exact .inr ⟨hcp, l1, l', hs, hc, hl, hcs, hg⟩
  unfold limitDecide at hr
  by_cases hp : (rg == .pending && !a.reqs.isEmpty) = true
  · rw [if_pos hp] at hr
    cases hq : reqAll rz lim k now a.reqs with
    | none =>
      rw [hq] at hr
      rw [hr]
      refine .inl ⟨rfl, ?_⟩
      rintro ⟨rfl, h2⟩
      exact Gate.noConfusion h2
    | some ld =>
      obtain ⟨l, d⟩ := ld
      rw [hq] at hr
      obtain ⟨hs, hc, -⟩ := reqAll_some rz lim l k now d a.reqs hq
      exact stage l .passed d hs hc hr
  · rw [if_neg hp] at hr
    exact stage lim rg 0 rfl rfl hr

end LeanNginx.Proofs

namespace LeanNginx

/-- The number of requests of key `k` holding a place in `limit_conn` zone `z` after a sequence of
calls, starting from `n`: one more for each `ask` of `k` whose `limit_conn` gate went from
undecided to passed with `z` in its list, one fewer for each `free` of `k` whose held list has
`z` (the shell frees exactly the list an `ask` returned, once the request is finished). -/
def connHeld (rz : List ReqZone) (cz : List ConnZone) (z : ConnZone) (k : ClientAddr) :
    Limiter → List LimEvent → Nat → Nat
  | _, [], n => n
  | lim, .ask k' now a rg cg :: es, n =>
    let r := limitDecide rz cz lim k' now a rg cg
    connHeld rz cz z k r.1 es
      (if k' == k && cg == .pending && (connAskOf a.conns z).isSome && r.2.2.1 == .passed then n + 1 else n)
  | lim, .free k' _ held :: es, n =>
    connHeld rz cz z k (connFree cz lim k' held) es (if k' == k && (connAskOf held z).isSome then n - 1 else n)

end LeanNginx

namespace LeanNginx.Proofs

theorem connZoneTry_cases (seed : Nat) (k : ClientAddr) (conns : List LimitConn) (z : ConnZone) (t t' : Table Nat)
    (h : connZoneTry seed k conns z t = some t') :
    (connAskOf conns z = none ∧ t' = t) ∨ (∃ c, connAskOf conns z = some c ∧ connAcquire seed t k c.max = some t') := by
  unfold connZoneTry at h
  cases hc : connAskOf conns z with
  | none => rw [hc] at h; cases h; left; exact ⟨rfl, rfl⟩
  | some c => rw [hc] at h; right; exact ⟨c, rfl, h⟩

/-- **The `limit_conn` count over the shell's calls.** For zone `z` (index `j`) and key `k`: the
count the zone keeps is the number of requests holding a place (`connHeld`), and it never exceeds
`M` when every `limit_conn` line naming `z` used for `k` has a limit of at most `M`. -/
theorem connHeld_inv (rz : List ReqZone) (cz : List ConnZone) (j : Nat) (z : ConnZone) (hz : cz[j]? = some z)
    (k : ClientAddr) (M : Nat) : ∀ (evs : List LimEvent) (lim : Limiter) (t : Table Nat) (n : Nat),
      lim.conns[j]? = some t → 0 < t.size → connCount lim.seed t k = n → n ≤ M →
      (∀ now a rg cg c, LimEvent.ask k now a rg cg ∈ evs → connAskOf a.conns z = some c → c.max ≤ M) →
      ∃ t', (limAfter rz cz lim evs).conns[j]? = some t' ∧
        connCount lim.seed t' k = connHeld rz cz z k lim evs n ∧ connHeld rz cz z k lim evs n ≤ M
  | [], lim, t, n, ht, _, hc, hn, _ => ⟨t, ht, hc, hn⟩
  | .free k' now held :: es, lim, t, n, ht, hs, hc, hn, hM => by
    obtain ⟨hget, -, hseed⟩ := connFree_get cz lim k' held j z t hz ht
    have hrel := connRelease_spec lim.seed t k' hs
    let t2 := if (connAskOf held z).isSome then connRelease lim.seed t k' else t
    have hs2 : 0 < t2.size := by
      show 0 < (if (connAskOf held z).isSome then connRelease lim.seed t k' else t).size
      split
      · rw [hrel.2.2]; exact hs
      · exact hs
    have hc2 : connCount lim.seed t2 k = (if k' == k && (connAskOf held z).isSome then n - 1 else n) := by
      show connCount lim.seed (if (connAskOf held z).isSome then connRelease lim.seed t k' else t) k = _
      by_cases ha : (connAskOf held z).isSome = true
      · rw [if_pos ha]
        by_cases hk : k' = k
        · subst hk; rw [hrel.1, hc]; simp [ha]
        · rw [hrel.2.1 k (Ne.symm hk), hc]
          have : (k' == k) = false := by simpa using hk
          simp [this]
      · rw [if_neg ha, hc]; simp [ha]
    have hn2 : (if k' == k && (connAskOf held z).isSome then n - 1 else n) ≤ M := by split <;> omega
    obtain ⟨t', h1, h2, h3⟩ := connHeld_inv rz cz j z hz k M es (connFree cz lim k' held) t2 _ hget hs2
      (by rw [hseed]; exact hc2) hn2 (fun now a rg cg c hm => hM now a rg cg c (List.mem_cons_of_mem _ hm))
    refine ⟨t', h1, ?_, h3⟩
    rw [hseed] at h2; exact h2
  | .ask k' now a rg cg :: es, lim, t, n, ht, hs, hc, hn, hM => by
    have hseed : (limitDecide rz cz lim k' now a rg cg).1.seed = lim.seed := (limitDecide_reqs rz cz lim k' now a rg cg).1
    have step : ∃ t2, (limitDecide rz cz lim k' now a rg cg).1.conns[j]? = some t2 ∧ 0 < t2.size ∧
        connCount lim.seed t2 k = (if k' == k && cg == .pending && (connAskOf a.conns z).isSome &&
          (limitDecide rz cz lim k' now a rg cg).2.2.1 == .passed then n + 1 else n) ∧
        (if k' == k && cg == .pending && (connAskOf a.conns z).isSome &&
          (limitDecide rz cz lim k' now a rg cg).2.2.1 == .passed then n + 1 else n) ≤ M := by
      rcases limitDecide_conns rz cz lim k' now a rg cg with ⟨hcs, hnp⟩ | ⟨hcp, l1, l, hs1, hc1, hl, hcs, hg⟩
      · have : (k' == k && cg == .pending && (connAskOf a.conns z).isSome &&
            (limitDecide rz cz lim k' now a rg cg).2.2.1 == .passed) = false := by
          cases h1 : (cg == .pending) <;> cases h2 : ((limitDecide rz cz lim k' now a rg cg).2.2.1 == .passed) <;>
            simp_all
        rw [this]
        exact ⟨t, by rw [hcs]; exact ht, hs, hc, hn⟩
      · have ht1 : l1.conns[j]? = some t := by rw [hc1]; exact ht
        obtain ⟨-, -, hall⟩ := connAll_some cz l1 l k' a.conns hl
        obtain ⟨t2, htry, hl2⟩ := hall j z t hz ht1
        refine ⟨t2, by rw [hcs]; exact hl2, ?_⟩
        rw [hs1] at htry
        rcases connZoneTry_cases _ _ _ _ _ _ htry with ⟨hna, rfl⟩ | ⟨c, hca, hacq⟩
        · refine ⟨hs, ?_, ?_⟩ <;> simp [hna, hc, hn]
        · obtain ⟨hlt, hplus, hother, hsize⟩ := connAcquire_spec lim.seed t t2 k' c.max hs hacq
          refine ⟨by rw [hsize]; exact hs, ?_⟩
          have hif : (k' == k && cg == .pending && (connAskOf a.conns z).isSome &&
              (limitDecide rz cz lim k' now a rg cg).2.2.1 == .passed) = (k' == k) := by
            rw [hg, hcp, hca]; cases (k' == k) <;> rfl
          rw [hif]
          by_cases hk : k' = k
          · subst hk
            have hmax := hM now a rg cg c List.mem_cons_self hca
            simp only [beq_self_eq_true, ↓reduceIte]
            rw [hplus, hc]; rw [hc] at hlt; exact ⟨rfl, by omega⟩
          · have : (k' == k) = false := by simpa using hk
            simp only [this, Bool.false_eq_true, ↓reduceIte]
            rw [hother k (Ne.symm hk), hc]; exact ⟨rfl, hn⟩
    obtain ⟨t2, h1, h2, h3, h4⟩ := step
    obtain ⟨t', g1, g2, g3⟩ := connHeld_inv rz cz j z hz k M es _ t2 _ h1 h2 (by rw [hseed]; exact h3) h4
      (fun now a rg cg c hm => hM now a rg cg c (List.mem_cons_of_mem _ hm))
    refine ⟨t', g1, ?_, g3⟩
    rw [hseed] at g2; exact g2

end LeanNginx.Proofs

namespace LeanNginx.Proofs

/-! ### Memory: every zone keeps its number of lists and at most `zoneWays` states per list -/

theorem optAll_length {γ : Type} : ∀ (xs : List (Option γ)) (cs : List γ), optAll xs = some cs → cs.length = xs.length
  | [], cs, h => by simp [optAll] at h; subst h; rfl
  | none :: _, _, h => by simp [optAll] at h
  | some a :: r, cs, h => by
    simp only [optAll, Option.map_eq_some_iff] at h
    obtain ⟨cs', h1, rfl⟩ := h
    simp [optAll_length r cs' h1]

theorem reqAll_length (rz : List ReqZone) (lim lim' : Limiter) (k : ClientAddr) (now d : Nat)
    (reqs : List LimitReq) (h : reqAll rz lim k now reqs = some (lim', d)) (hl : lim.reqs.length = rz.length) :
    lim'.reqs.length = rz.length := by
  unfold reqAll at h
  split at h
  · split at h
    · rename_i res hres
      cases h
      simp [optAll_length _ _ hres, hl]
    · cases h
  · cases h

theorem connAll_length (cz : List ConnZone) (lim lim' : Limiter) (k : ClientAddr) (conns : List LimitConn)
    (h : connAll cz lim k conns = some lim') (hl : lim.conns.length = cz.length) : lim'.conns.length = cz.length := by
  unfold connAll at h
  split at h
  · simp only [Option.map_eq_some_iff] at h
    obtain ⟨ts, hts, rfl⟩ := h
    simp [optAll_length _ _ hts, hl]
  · cases h

theorem connRelease_bounded (seed : Nat) (t : Table Nat) (k : ClientAddr) (hs : 0 < t.size)
    (hb : Table.Bounded t) : Table.Bounded (connRelease seed t k) := by
  have he : connRelease seed t k = t.setIfInBounds (keySet seed t.size k)
      ((if ((t.bucket seed k).lookup k).getD 0 ≤ 1 then (t.bucket seed k).filter (·.1 != k)
      else (k, ((t.bucket seed k).lookup k).getD 0 - 1) :: (t.bucket seed k).filter (·.1 != k)),
        t.floor seed k) := rfl
  rw [he]
  have hbk := bucket_bounded t seed k hs hb
  intro x hx
  rcases Array.mem_or_eq_of_mem_setIfInBounds hx with hx | hx
  · exact hb x hx
  · subst hx
    dsimp only
    split
    · exact Nat.le_trans (List.length_filter_le _ _) hbk
    · rename_i hc
      cases hl : (t.bucket seed k).lookup k with
      | none => rw [hl] at hc; simp at hc
      | some v =>
        have h1 := filter_length_lt (fun x : ClientAddr × Nat => x.1 != k) _ (k, v) (lookup_mem k _ v hl)
          (bne_self_eq_false k)
        rw [List.length_cons]
        exact Nat.le_trans h1 hbk

/-- Every zone of the limiter has its configured number of lists, each of at most `zoneWays`
states. -/
def ZonesOk (rz : List ReqZone) (cz : List ConnZone) (lim : Limiter) : Prop :=
  lim.reqs.length = rz.length ∧ lim.conns.length = cz.length ∧
  (∀ (j : Nat) (z : ReqZone) (t : Table ReqNode), rz[j]? = some z → lim.reqs[j]? = some t →
    t.size = max 1 z.sets ∧ Table.Bounded t) ∧
  (∀ (j : Nat) (z : ConnZone) (t : Table Nat), cz[j]? = some z → lim.conns[j]? = some t →
    t.size = max 1 z.sets ∧ Table.Bounded t)

theorem table_empty_bounded {α : Type} (n : Nat) : Table.Bounded (Table.empty n : Table α) := by
  intro b hb
  simp only [Table.empty, Array.mem_replicate] at hb
  rw [hb.2]; simp

theorem zonesOk_init (seed : Nat) (rz : List ReqZone) (cz : List ConnZone) : ZonesOk rz cz (Limiter.init seed rz cz) := by
  refine ⟨by simp [Limiter.init], by simp [Limiter.init], ?_, ?_⟩
  · intro j z t hz ht
    rw [init_reqs_get seed rz cz j z hz] at ht; cases ht
    exact ⟨table_empty_size _, table_empty_bounded _⟩
  · intro j z t hz ht
    rw [init_conns_get seed rz cz j z hz] at ht; cases ht
    exact ⟨table_empty_size _, table_empty_bounded _⟩

theorem zonesOk_reqAll (rz : List ReqZone) (cz : List ConnZone) (lim lim' : Limiter) (k : ClientAddr) (now d : Nat)
    (reqs : List LimitReq) (h : reqAll rz lim k now reqs = some (lim', d)) (ok : ZonesOk rz cz lim) :
    ZonesOk rz cz lim' := by
  obtain ⟨hs, hc, hall⟩ := reqAll_some rz lim lim' k now d reqs h
  refine ⟨reqAll_length rz lim lim' k now d reqs h ok.1, by rw [hc]; exact ok.2.1, ?_, by rw [hc]; exact ok.2.2.2⟩
  intro j z t' hz ht'
  have hlen : j < lim.reqs.length := by
    have := (List.getElem?_eq_some_iff.mp hz).1; rw [ok.1]; exact this
  obtain ⟨t, ht⟩ : ∃ t, lim.reqs[j]? = some t := ⟨_, List.getElem?_eq_getElem hlen⟩
  obtain ⟨t2, dd, htry, hl⟩ := hall j z t hz ht
  rw [hl] at ht'; cases ht'
  obtain ⟨hsz, hb⟩ := ok.2.2.1 j z t hz ht
  unfold reqZoneTry at htry
  split at htry
  · cases htry; exact ⟨hsz, hb⟩
  · simp only [Option.map_eq_some_iff] at htry
    obtain ⟨⟨e, t3⟩, h1, h2⟩ := htry
    cases h2
    obtain ⟨-, -, hput⟩ := reqTry_some _ _ _ _ _ _ _ _ h1
    have hpos : 0 < t.size := by rw [hsz]; omega
    rw [hput]
    exact ⟨by rw [putEvict_size, hsz], putEvict_bounded _ _ _ _ _ _ hpos hb⟩

theorem zonesOk_connAll (cz : List ConnZone) (lim lim' : Limiter) (k : ClientAddr)
    (conns : List LimitConn) (h : connAll cz lim k conns = some lim') (hlen0 : lim.conns.length = cz.length)
    (ok : ∀ (j : Nat) (z : ConnZone) (t : Table Nat), cz[j]? = some z → lim.conns[j]? = some t →
      t.size = max 1 z.sets ∧ Table.Bounded t) :
    lim'.conns.length = cz.length ∧ (∀ (j : Nat) (z : ConnZone) (t : Table Nat), cz[j]? = some z →
      lim'.conns[j]? = some t → t.size = max 1 z.sets ∧ Table.Bounded t) := by
  obtain ⟨hs, hr, hall⟩ := connAll_some cz lim lim' k conns h
  refine ⟨connAll_length cz lim lim' k conns h hlen0, ?_⟩
  intro j z t' hz ht'
  have hlen : j < lim.conns.length := by
    have := (List.getElem?_eq_some_iff.mp hz).1; rw [hlen0]; exact this
  obtain ⟨t, ht⟩ : ∃ t, lim.conns[j]? = some t := ⟨_, List.getElem?_eq_getElem hlen⟩
  obtain ⟨t2, htry, hl⟩ := hall j z t hz ht
  rw [hl] at ht'; cases ht'
  obtain ⟨hsz, hb⟩ := ok j z t hz ht
  rcases connZoneTry_cases _ _ _ _ _ _ htry with ⟨_, rfl⟩ | ⟨c, _, hacq⟩
  · exact ⟨hsz, hb⟩
  · have hpos : 0 < t.size := by rw [hsz]; omega
    unfold connAcquire at hacq
    simp only at hacq
    split at hacq
    · exact ⟨by rw [table_put_size _ _ _ _ _ _ hacq, hsz], table_put_bounded _ _ _ _ _ _ hpos hacq hb⟩
    · cases hacq

theorem zonesOk_step (rz : List ReqZone) (cz : List ConnZone) (lim : Limiter) (e : LimEvent)
    (ok : ZonesOk rz cz lim) : ZonesOk rz cz (limStep rz cz lim e).1 := by
  cases e with
  | free k now held =>
    refine ⟨ok.1, by simp [limStep, connFree, ok.2.1], ok.2.2.1, ?_⟩
    intro j z t' hz ht'
    have hlen : j < lim.conns.length := by
      have := (List.getElem?_eq_some_iff.mp hz).1; rw [ok.2.1]; exact this
    obtain ⟨t, ht⟩ : ∃ t, lim.conns[j]? = some t := ⟨_, List.getElem?_eq_getElem hlen⟩
    obtain ⟨hget, -, -⟩ := connFree_get cz lim k held j z t hz ht
    simp only [limStep] at ht'
    rw [hget] at ht'; cases ht'
    obtain ⟨hsz, hb⟩ := ok.2.2.2 j z t hz ht
    have hpos : 0 < t.size := by rw [hsz]; omega
    split
    · exact ⟨by rw [(connRelease_spec lim.seed t k hpos).2.2, hsz], connRelease_bounded _ _ _ hpos hb⟩
    · exact ⟨hsz, hb⟩
  | ask k now a rg cg =>
    rw [limStep_ask]
    -- the `limit_req` part, then the `limit_conn` part
    have hd := limitDecide_reqs rz cz lim k now a rg cg
    have hc := limitDecide_conns rz cz lim k now a rg cg
    have okR : ZonesOk rz cz { lim with reqs := (limitDecide rz cz lim k now a rg cg).1.reqs } := by
      rcases hd.2 with ⟨_, ⟨d, l, hq, hreqs, _⟩ | ⟨_, hreqs, _⟩⟩ | ⟨_, hreqs, _⟩
      · have := zonesOk_reqAll rz cz lim l k now d a.reqs hq ok
        rw [hreqs]
        obtain ⟨-, hcl, -⟩ := reqAll_some rz lim l k now d a.reqs hq
        exact ⟨this.1, ok.2.1, this.2.2.1, ok.2.2.2⟩
      · rw [hreqs]; exact ok
      · rw [hreqs]; exact ok
    rcases hc with ⟨hcs, _⟩ | ⟨_, l1, l, hs1, hc1, hl, hcs, _⟩
    · exact ⟨okR.1, by rw [hcs]; exact ok.2.1, okR.2.2.1, by rw [hcs]; exact ok.2.2.2⟩
    · have := zonesOk_connAll cz l1 l k a.conns hl (by rw [hc1]; exact ok.2.1) (by rw [hc1]; exact ok.2.2.2)
      exact ⟨okR.1, by rw [hcs]; exact this.1, okR.2.2.1, by rw [hcs]; exact this.2⟩

end LeanNginx.Proofs

namespace LeanNginx.Proofs

/-- **Memory per zone is bounded.** After any sequence of the shell's calls from a fresh limiter,
every `limit_req_zone`/`limit_conn_zone` keeps exactly its configured number of lists
(`max 1 sets`), each holding at most `zoneWays` states. -/
theorem limAfter_zonesOk (rz : List ReqZone) (cz : List ConnZone) : ∀ (evs : List LimEvent) (lim : Limiter),
    ZonesOk rz cz lim → ZonesOk rz cz (limAfter rz cz lim evs)
  | [], _, ok => ok
  | e :: es, lim, ok => limAfter_zonesOk rz cz es _ (zonesOk_step rz cz lim e ok)

end LeanNginx.Proofs
