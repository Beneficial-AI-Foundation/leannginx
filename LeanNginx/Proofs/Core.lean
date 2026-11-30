import LeanNginx.Proofs.Serve
import LeanNginx.Proofs.Wire
/-! Lemmas for `LeanNginx/SpecCore.lean`: the request head as parsed, decimal digits, location
precedence, the shape of routing answers, and response details. -/

set_option linter.unusedSimpArgs false

namespace LeanNginx.Proofs
open LeanNginx

/-! ## The request head -/

/-- Everything `parseRequest` checked, tied to the bytes of the head. -/
theorem parseRequest_shape (head : Bytes) (r : Request) (h : parseRequest head = .ok r) :
    ∃ line rest v thost, headLines head = line :: rest ∧
      splitOnByte 32 line = [r.method, r.target, v] ∧ isToken r.method = true ∧
      parseVersion v = .ok r.minor ∧ parseTarget r.target = .ok (thost, r.path, r.query) ∧
      parseFields rest = some r.headers ∧
      headerVals r.headers b!"transfer-encoding" = [] ∧ singletonsOk r.headers = true ∧
      parseContentLength r.headers = .ok r.contentLength ∧
      parseHost r.minor thost r.headers = .ok r.host ∧ hostOk' r.host = true := by
  unfold parseRequest at h
  repeat' (first | split at h | (simp at h; done) | cases h)
  rename_i line rest hl _ m t v hs hm _ minor hv _ thost path query ht _ fields hf hte hsg _ cl hcl
    _ host hh hok
  refine ⟨line, rest, v, thost, hl, hs, ?_, hv, ht, hf, ?_, ?_, hcl, hh, hok⟩
  · simpa using hm
  · simpa using hte
  · simpa using hsg

theorem toLower_idem_nat : ∀ n, n < 256 → toLower (toLower n.toUInt8) = toLower n.toUInt8 := by
  decide +kernel

theorem toLower_idem (c : UInt8) : toLower (toLower c) = toLower c := by
  have := toLower_idem_nat c.toNat c.toNat_lt
  simpa using this

theorem lowerB_idem (b : Bytes) : lowerB (lowerB b) = lowerB b := by
  simp [lowerB, List.map_map, Function.comp_def, toLower_idem]

theorem parseField_lower (l : Bytes) (f : Bytes × Bytes) (h : parseField l = some f) :
    lowerB f.1 = f.1 := by
  unfold parseField at h
  split at h
  · simp at h
  · dsimp only at h
    split at h
    · simp at h; subst h; exact lowerB_idem _
    · simp at h

theorem parseFields_lower : ∀ (ls : List Bytes) (fs : List (Bytes × Bytes)), parseFields ls = some fs →
    ∀ f ∈ fs, lowerB f.1 = f.1
  | [], fs, h => by simp [parseFields] at h; subst h; simp
  | l :: ls, fs, h => by
    simp only [parseFields, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨f, hf, fs', hfs, rfl⟩ := h
    intro g hg
    cases List.mem_cons.mp hg with
    | inl e => subst e; exact parseField_lower l _ hf
    | inr e => exact parseFields_lower ls fs' hfs g e

theorem parseContentLength_none (hs : List (Bytes × Bytes)) (n : Nat)
    (h : parseContentLength hs = .ok n) (hn : headerVals hs b!"content-length" = []) : n = 0 := by
  unfold parseContentLength at h
  rw [hn] at h
  cases h; rfl

theorem singletonsOk_at_most_one (hs : List (Bytes × Bytes)) (h : singletonsOk hs = true) :
    ∀ n ∈ singletonFields, (headerVals hs n).length ≤ 1 := by
  intro n hn
  have := List.all_eq_true.mp h n hn
  simpa using this

theorem parseHost_some_header (minor : Nat) (th : Option Bytes) (hs : List (Bytes × Bytes))
    (host : Option Bytes) (h : parseHost minor th hs = .ok host) (hm : minor = 1) :
    ∃ hv, headerVals hs b!"host" = [hv] := by
  unfold parseHost at h
  split at h
  · subst hm; simp at h
  · exact ⟨_, ‹_›⟩
  · simp at h

/-! ## Request targets -/

theorem splitFirst_recon (sep : UInt8) : ∀ b,
    (match splitFirst sep b with
     | (a, some s) => a ++ sep :: s
     | (a, none) => a) = b ∧ sep ∉ (splitFirst sep b).1
  | [] => by simp [splitFirst]
  | c :: rest => by
    have ih := splitFirst_recon sep rest
    simp only [splitFirst]
    by_cases hc : c = sep
    · subst hc; simp
    · have hc' : (c == sep) = false := by simpa using hc
      simp only [hc', Bool.false_eq_true, ↓reduceIte]
      obtain ⟨ih1, ih2⟩ := ih
      revert ih1 ih2
      cases splitFirst sep rest with
      | mk a s =>
        cases s with
        | none =>
          intro h1 h2
          refine ⟨by simp only at h1 ⊢; rw [h1], ?_⟩
          simp only [List.mem_cons, not_or]
          exact ⟨fun e => hc e.symm, h2⟩
        | some x =>
          intro h1 h2
          refine ⟨by simp only at h1 ⊢; rw [← h1]; rfl, ?_⟩
          simp only [List.mem_cons, not_or]
          exact ⟨fun e => hc e.symm, h2⟩

theorem splitFirst_some (sep : UInt8) (b a s : Bytes) (h : splitFirst sep b = (a, some s)) :
    b = a ++ sep :: s ∧ sep ∉ a := by
  have := splitFirst_recon sep b
  rw [h] at this
  exact ⟨this.1.symm, this.2⟩

theorem splitFirst_none (sep : UInt8) (b a : Bytes) (h : splitFirst sep b = (a, none)) :
    b = a ∧ sep ∉ a := by
  have := splitFirst_recon sep b
  rw [h] at this
  exact ⟨this.1.symm, this.2⟩

/-- Splitting a target that starts with `/` gives a path that starts with `/`. -/
theorem splitTarget_slash (t : Bytes) (h : t.head? = some 47) :
    (splitTarget t).1.head? = some 47 := by
  cases t with
  | nil => simp at h
  | cons c rest =>
    simp at h; subst h
    simp only [splitTarget, splitFirst]
    rfl

theorem withQuery_split (t : Bytes) :
    withQuery (splitTarget t).1 (splitTarget t).2 = t := by
  have := (splitFirst_recon 63 t).1
  simp only [splitTarget]
  revert this
  cases splitFirst 63 t with
  | mk a s => cases s <;> simp [withQuery]

theorem parseTarget_path_slash (t : Bytes) (th : Option Bytes) (p : Bytes) (q : Option Bytes)
    (h : parseTarget t = .ok (th, p, q)) : p.head? = some 47 := by
  unfold parseTarget at h
  split at h
  · simp at h
  · split at h
    · simp at h
    · split at h
      · rename_i rest
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨_, hp, _⟩ := h
        rw [← hp]; exact splitTarget_slash _ rfl
      · split at h
        · simp only at h
          split at h
          · simp only [Except.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨_, hp, _⟩ := h
            rw [← hp]; exact splitTarget_slash _ rfl
          · simp at h
        · simp at h

theorem parseTarget_origin (t : Bytes) (th : Option Bytes) (p : Bytes) (q : Option Bytes)
    (h : parseTarget t = .ok (th, p, q)) (ht : t.head? = some 47) :
    th = none ∧ withQuery p q = t := by
  unfold parseTarget at h
  split at h
  · simp at h
  · split at h
    · simp at h
    · split at h
      · simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨h1, hp, hq⟩ := h
        refine ⟨h1.symm, ?_⟩
        rw [← hp, ← hq]; exact withQuery_split _
      · rename_i hn
        cases t with
        | nil => simp at ht
        | cons c rest =>
          simp at ht; subst ht; exact absurd rfl (hn rest)

/-! ## Decimal digits -/

theorem digit_facts : ∀ d, d < 10 → isDigit (48 + d).toUInt8 = true ∧ (48 + d).toUInt8.toNat - 48 = d := by
  decide +kernel

theorem decDigits_go_acc : ∀ fuel n (acc : Bytes), n < fuel →
    decDigits.go fuel n acc = decDigits.go fuel n [] ++ acc
  | 0, _, _, h => by omega
  | fuel + 1, n, acc, h => by
    simp only [decDigits.go]
    split
    · simp
    · rw [decDigits_go_acc fuel (n / 10) _ (by omega), decDigits_go_acc fuel (n / 10) [_] (by omega)]
      simp

theorem decDigits_go_fuel : ∀ fuel fuel' n (acc : Bytes), n < fuel → n < fuel' →
    decDigits.go fuel n acc = decDigits.go fuel' n acc
  | 0, _, _, _, h, _ => by omega
  | _, 0, _, _, _, h => by omega
  | fuel + 1, fuel' + 1, n, acc, h, h' => by
    simp only [decDigits.go]
    split
    · rfl
    · exact decDigits_go_fuel fuel fuel' (n / 10) _ (by omega) (by omega)

theorem decDigits_small (n : Nat) (h : n < 10) : decDigits n = [(48 + n % 10).toUInt8] := by
  simp [decDigits, decDigits.go, h]

theorem decDigits_step (n : Nat) (h : 10 ≤ n) :
    decDigits n = decDigits (n / 10) ++ [(48 + n % 10).toUInt8] := by
  have hn : ¬ n < 10 := by omega
  have e : decDigits n = decDigits.go n (n / 10) [(48 + n % 10).toUInt8] := by
    show decDigits.go (n + 1) n [] = _
    simp only [decDigits.go, hn, ↓reduceIte]
  rw [e, decDigits_go_acc _ _ _ (by omega),
    decDigits_go_fuel n (n / 10 + 1) (n / 10) [] (by omega) (by omega)]
  rfl

theorem decDigits_props : ∀ n, decDigits n ≠ [] ∧ (decDigits n).all isDigit = true ∧
    (decDigits n).foldl (fun acc c => acc * 10 + (c.toNat - 48)) 0 = n ∧
    ∀ k, n < 10 ^ (k + 1) → (decDigits n).length ≤ k + 1
  | n => by
    have hd := digit_facts (n % 10) (Nat.mod_lt _ (by decide))
    by_cases h : n < 10
    · rw [decDigits_small n h]
      refine ⟨by simp, by simp only [List.all_cons, List.all_nil, hd.1, Bool.and_true], ?_,
        fun k _ => by simp⟩
      simp [hd.2]; omega
    · have ih := decDigits_props (n / 10)
      rw [decDigits_step n (by omega)]
      refine ⟨by simp, by simp only [List.all_append, List.all_cons, List.all_nil, ih.2.1, hd.1,
        Bool.and_true], ?_, ?_⟩
      · rw [List.foldl_append, ih.2.2.1]; simp [hd.2]; omega
      · intro k hk
        cases k with
        | zero => simp at hk; omega
        | succ k =>
          have := ih.2.2.2 k (by rw [Nat.pow_succ] at hk; omega)
          simp; omega
termination_by n => n
decreasing_by omega

/-- `parseNat?` reads `decDigits n` back as `n`, for every `n` with at most 18 digits. -/
theorem parseNat_decDigits (n : Nat) (h : n < 10 ^ 18) : parseNat? (decDigits n) = some n := by
  obtain ⟨hne, hall, hval, hlen⟩ := decDigits_props n
  have hl := hlen 17 h
  unfold parseNat?
  have : (decDigits n).isEmpty = false := by cases hd : decDigits n <;> simp_all
  simp [this, hall, hval]
  omega

/-! ## Location precedence -/

theorem longest_eq (ls : List Location) (p : Location) (hp : p ∈ ls)
    (huniq : ∀ l ∈ ls, l = p ∨ l.uri.length < p.uri.length) :
    longest ls none = some p := by
  cases hq : longest ls none with
  | none =>
    exfalso
    have : ∀ (ls : List Location) (b : Option Location), ls ≠ [] → longest ls b ≠ none := by
      intro ls
      induction ls with
      | nil => intro _ h; exact absurd rfl h
      | cons x xs ih =>
        intro b _
        simp only [longest]
        cases xs with
        | nil => simp only [longest]; split <;> (try split) <;> simp
        | cons y ys => exact ih _ (by simp)
    exact this ls none (by intro e; subst e; simp at hp) hq
  | some q =>
    have hmax := (longest_max ls none q hq).1 p hp
    rcases longest_mem ls none q hq with hm | hb
    · rcases huniq q hm with rfl | hlt
      · rfl
      · omega
    · simp at hb

/-! ## The actions a stat program can end in -/

/-- Every action the program can end in, whatever the `stat` answers, satisfies `P`. -/
def _root_.LeanNginx.Step.Ends (P : Action → Prop) : Step → Prop
  | .done a => P a
  | .stat _ k => ∀ r, (k r).Ends P

theorem ends_run (P : Action → Prop) (o : Bytes → Option Kind) :
    ∀ s : Step, s.Ends P → P (s.run o)
  | .done a, h => h
  | .stat p k, h => by simp only [Step.run]; exact ends_run P o (k (o p)) (h (o p))

theorem serveDir_ends (P : Action → Prop) (eff : Settings) (np : NPath) (base : Bytes)
    (segs : List Bytes) (hint : ∀ np q, P (.internal np q)) (hauto : ∀ p, P (.autoindex p))
    (herr : ∀ c, 400 ≤ c → c ≤ 599 → P (.error c)) :
    ∀ idxs, (serveDir eff np base segs idxs).Ends P
  | [] => by
    simp only [serveDir, Step.Ends]
    intro r
    split
    · split
      · exact hauto _
      · exact herr 403 (by decide) (by decide)
    · exact herr 404 (by decide) (by decide)
  | idx :: rest => by
    simp only [serveDir]
    split
    · simp only [Step.Ends]
      intro r
      split
      · exact hint _ _
      · exact serveDir_ends P eff np base segs hint hauto herr rest
    · exact serveDir_ends P eff np base segs hint hauto herr rest

theorem tryFilesCode_range (c : Bytes) : 400 ≤ tryFilesCode c ∧ tryFilesCode c ≤ 599 := by
  unfold tryFilesCode
  split
  · split
    · rename_i h; simp at h; omega
    · decide
  · decide

theorem tryFiles_ends (P : Action → Prop) (l : Location) (eff : Settings) (v : Vars)
    (q : Option Bytes) (own guarded : NPath → Bool)
    (hfile : ∀ p s m, P (.file p s m)) (hint : ∀ np q, P (.internal np q))
    (hauto : ∀ p, P (.autoindex p)) (herr : ∀ c, 400 ≤ c → c ≤ 599 → P (.error c)) :
    ∀ items, (tryFiles l eff v q own guarded items).Ends P
  | [] => by simp only [tryFiles, Step.Ends]; exact herr 404 (by decide) (by decide)
  | [last] => by
    simp only [tryFiles]
    split
    · exact herr _ (tryFilesCode_range _).1 (tryFilesCode_range _).2
    · split
      · exact hint _ _
      · exact herr 500 (by decide) (by decide)
  | item :: r :: rs => by
    have ih := tryFiles_ends P l eff v q own guarded hfile hint hauto herr (r :: rs)
    simp only [tryFiles]
    split
    · exact ih
    · split
      · exact ih
      · split
        · exact hint _ _
        simp only [Step.Ends]
        intro res
        split
        · split
          · exact ih
          · split
            · exact hfile _ _ _
            · exact hint _ _
        · split
          · split
            · exact serveDir_ends P eff _ _ _ hint hauto herr _
            · exact hint _ _
          · exact ih
        · exact ih

theorem serveStatic_ends (P : Action → Prop) (l : Location) (eff : Settings) (np : NPath)
    (q : Option Bytes)
    (hfile : ∀ p s m, P (.file p s m)) (hint : ∀ np q, P (.internal np q))
    (hauto : ∀ p, P (.autoindex p)) (herr : ∀ c, 400 ≤ c → c ≤ 599 → P (.error c))
    (hred : P (.redirect 301 (withQuery (percentEncode (np.uri ++ [47])) q))) :
    (serveStatic l eff np q).Ends P := by
  unfold serveStatic
  split
  · exact herr 404 (by decide) (by decide)
  · split
    · exact serveDir_ends P eff np _ _ hint hauto herr _
    · simp only [Step.Ends]
      intro r
      split
      · exact hfile _ _ _
      · exact hred
      · exact herr 404 (by decide) (by decide)

/-- Which actions `route` can end in, by where they come from: a `return` (server or location
level), a proxy, a 400/405 decided before any file is looked at, or the file-serving programs. -/
theorem route_ends (P : Action → Prop) (h : HttpConf) (sv : Server) (req : Request) (v : Vars)
    (np : NPath)
    (hsret : ∀ r, sv.ret = some r → P (retAction v r))
    (hlret : ∀ r, sv.ret = none →
      ((selectLocation sv.locations np.uri).getD defaultLocation).ret = some r → P (retAction v r))
    (hproxy : ∀ up t, P (.proxy up t))
    (hfile : ∀ p s m, P (.file p s m)) (hint : ∀ np q, P (.internal np q))
    (hauto : ∀ p, P (.autoindex p)) (herr : ∀ c, 400 ≤ c → c ≤ 599 → P (.error c))
    (hred : sv.ret = none → ((selectLocation sv.locations np.uri).getD defaultLocation).ret = none →
      P (.redirect 301 (withQuery (percentEncode (np.uri ++ [47])) req.query))) :
    (route h sv req v np).Ends P := by
  unfold route
  split
  · exact hsret _ ‹_›
  · rename_i hs
    simp only
    split
    · exact hlret _ hs ‹_›
    · split
      · exact herr 400 (by decide) (by decide)
      · exact hproxy _ _
    · rename_i hl _
      split
      · exact herr 405 (by decide) (by decide)
      · split
        · exact tryFiles_ends P _ _ _ _ _ _ hfile hint hauto herr _
        · exact serveStatic_ends P _ _ _ _ hfile hint hauto herr (hred hs hl)

end LeanNginx.Proofs

namespace LeanNginx.Proofs
open LeanNginx

theorem retAction_redirect (v : Vars) (r : Nat × Option Bytes) (c : Nat) (loc : Bytes)
    (h : retAction v r = .redirect c loc) :
    ∃ t, r = (c, some t) ∧ redirectCodes.contains c = true ∧ loc = expand v t := by
  unfold retAction at h
  split at h
  · cases h
  · split at h
    · rename_i hc; cases h; exact ⟨_, rfl, hc, rfl⟩
    · cases h
  · cases h

theorem retAction_error (v : Vars) (r : Nat × Option Bytes) (c : Nat)
    (h : retAction v r = .error c) : r = (c, none) := by
  unfold retAction at h
  split at h
  · cases h
  · split at h <;> cases h
  · cases h; rfl

/-! ## Byte classes -/

theorem isDigit_ne_nat : ∀ n, n < 256 → isDigit n.toUInt8 = true → n ≠ 44 ∧ n ≠ 45 := by
  decide +kernel

theorem isDigit_ne (c : UInt8) (h : isDigit c = true) : c ≠ 44 ∧ c ≠ 45 := by
  have := isDigit_ne_nat c.toNat c.toNat_lt (by simpa using h)
  refine ⟨fun e => ?_, fun e => ?_⟩ <;> subst e <;> simp at this

theorem parseNat_digits (b : Bytes) (n : Nat) (h : parseNat? b = some n) :
    b ≠ [] ∧ ∀ c ∈ b, isDigit c = true := by
  unfold parseNat? at h
  split at h
  · cases h
  · rename_i hb
    simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hb
    obtain ⟨⟨h1, _⟩, h3⟩ := hb
    refine ⟨fun e => by subst e; simp at h1, fun c hc => ?_⟩
    have := List.all_eq_true.mp (by simpa using h3) c hc
    simpa using this

theorem splitFirst_app (sep : UInt8) : ∀ (a b : Bytes), sep ∉ a → splitFirst sep (a ++ sep :: b) = (a, some b)
  | [], b, _ => by simp [splitFirst]
  | x :: a, b, h => by
    have hx : x ≠ sep := fun e => h (e ▸ List.mem_cons_self)
    have ih := splitFirst_app sep a b (fun hm => h (List.mem_cons_of_mem _ hm))
    simp only [List.cons_append, splitFirst, ih]
    simp [hx]

theorem stripPrefix_app (p b : Bytes) : stripPrefix? p (p ++ b) = some b := by
  simp [stripPrefix?]

/-- `resolveRange` on a well-formed `bytes=first-last` range-spec. -/
theorem resolveRange_first_last (size : Nat) (a b : Bytes) (s e : Nat) (ha : parseNat? a = some s)
    (hb : parseNat? b = some e) :
    resolveRange size (b!"bytes=" ++ a ++ 45 :: b) =
      if e < s then .full else if size ≤ s then .unsat else .part s (min e (size - 1)) := by
  obtain ⟨hane, hadig⟩ := parseNat_digits a s ha
  obtain ⟨hbne, hbdig⟩ := parseNat_digits b e hb
  have hsep : (45 : UInt8) ∉ a := fun hm => (isDigit_ne _ (hadig _ hm)).2 rfl
  have hnc : (a ++ 45 :: b).contains 44 = false := by
    simp only [List.contains_eq_any_beq, List.any_eq_false, beq_iff_eq]
    intro x hx e
    subst e
    rcases List.mem_append.mp hx with hm | hm
    · exact (isDigit_ne _ (hadig _ hm)).1 rfl
    · rcases List.mem_cons.mp hm with e | hm
      · cases e
      · exact (isDigit_ne _ (hbdig _ hm)).1 rfl
  have hae : a.isEmpty = false := by cases a <;> simp_all
  have hbe : b.isEmpty = false := by cases b <;> simp_all
  unfold resolveRange
  rw [List.append_assoc, stripPrefix_app]
  simp only [hnc, Bool.false_eq_true, ↓reduceIte, splitFirst_app 45 a b hsep, hae, ha, hbe, hb]

theorem acceptsGzip_refused' (hs : List (Bytes × Bytes)) (i : Bytes × List Bytes)
    (hi : i ∈ aeItems hs) (hg : i.1 = b!"gzip") (hr : aeRefused i.2 = true) :
    acceptsGzip hs = false := by
  unfold acceptsGzip
  have hany : (aeItems hs).any (·.1 == b!"gzip") = true :=
    List.any_eq_true.mpr ⟨i, hi, by simp [hg]⟩
  simp only [hany, ↓reduceIte, List.all_eq_false]
  exact ⟨i, hi, by simp [hg, hr]⟩

theorem acceptsGzip_sound' (hs : List (Bytes × Bytes)) (h : acceptsGzip hs = true) :
    ∃ i ∈ aeItems hs, (i.1 = b!"gzip" ∨ i.1 = b!"*") ∧ aeRefused i.2 = false := by
  unfold acceptsGzip at h
  simp only at h
  split at h
  · rename_i hany
    obtain ⟨i, hi, hg⟩ := List.any_eq_true.mp hany
    have := List.all_eq_true.mp h i hi
    simp only [beq_iff_eq] at hg
    simp only [hg, bne_self_eq_false, Bool.false_or, Bool.not_eq_eq_eq_not, Bool.not_true] at this
    exact ⟨i, hi, Or.inl hg, this⟩
  · obtain ⟨i, hi, hs'⟩ := List.any_eq_true.mp h
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_eq_eq_not, Bool.not_true] at hs'
    exact ⟨i, hi, Or.inr hs'.1, hs'.2⟩

theorem acceptsGzip_star' (hs : List (Bytes × Bytes))
    (hno : ∀ i ∈ aeItems hs, i.1 ≠ b!"gzip") :
    acceptsGzip hs = (aeItems hs).any fun i => i.1 == b!"*" && !aeRefused i.2 := by
  unfold acceptsGzip
  have : (aeItems hs).any (·.1 == b!"gzip") = false := by
    simp only [List.any_eq_false, beq_iff_eq]
    exact hno
  simp [this]
