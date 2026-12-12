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
      (∃ t, splitOnByte 32 line = [r.method, t, v] ∧ r.target = dropFragment t) ∧ isToken r.method = true ∧
      parseVersion v = .ok r.minor ∧ parseTarget r.target = .ok (thost, r.path, r.query) ∧
      parseFields rest = some r.headers ∧
      bodyFraming r.minor r.headers = .ok r.chunked ∧ singletonsOk r.headers = true ∧
      parseContentLength r.headers = .ok r.contentLength ∧
      parseHost r.minor thost r.headers = .ok r.host ∧ hostOk' r.host = true := by
  unfold parseRequest at h
  repeat' (first | split at h | (simp at h; done) | cases h)
  rename_i line rest hl _ m t v hs hm _ minor hv _ thost path query ht _ fields hf _ chunked hte hsg _ cl hcl
    _ host hh hok
  refine ⟨line, rest, v, thost, hl, ⟨t, hs, rfl⟩, ?_, hv, ht, hf, ?_, ?_, hcl, hh, hok⟩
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
      · simp only [Step.Ends]
        intro r'
        split
        · exact serveDir_ends P eff np base segs hint hauto herr rest
        · exact herr 404 (by decide) (by decide)
    · split
      · rcases absIndex_cases idx with ⟨np', _, he⟩ | he <;> rw [he]
        · exact hint _ _
        · exact herr 500 (by decide) (by decide)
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
    (hred : P (.redirect 301 (dirRedirect np q))) :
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
      P (.redirect 301 (dirRedirect np req.query))) :
    (route h sv req v np).Ends P := by
  unfold route
  split
  · exact hsret _ ‹_›
  · rename_i hs
    simp only
    split
    · exact hlret _ hs ‹_›
    · split
      · exact herr 405 (by decide) (by decide)
      · split
        · exact herr 400 (by decide) (by decide)
        · show P _
          unfold proxyTo
          (repeat' split) <;> first | exact hproxy _ _ | exact herr 400 (by decide) (by decide) |
            exact herr 414 (by decide) (by decide)
    · rename_i hl _
      split
      · show P _
        split
        · exact herr 405 (by decide) (by decide)
        · exact herr 501 (by decide) (by decide)
      · split
        · exact tryFiles_ends P _ _ _ _ _ _ hfile hint hauto herr _
        · exact serveStatic_ends P _ _ _ _ hfile hint hauto herr (hred hs hl)

end LeanNginx.Proofs

namespace LeanNginx.Proofs
open LeanNginx

theorem retAction_redirect (v : Vars) (r : Nat × Option Bytes) (c : Nat) (loc : Bytes)
    (h : retAction v r = .redirect c loc) :
    ∃ t, r = (c, some t) ∧ redirectCodes.contains c = true ∧ loc = redirectTarget v t := by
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

/-! ## Variable expansion -/

theorem takeVarChars_sub : ∀ b : Bytes, ∀ c ∈ (takeVarChars b).2, c ∈ b
  | [] => by simp [takeVarChars]
  | x :: rest => by
    intro c hc
    simp only [takeVarChars] at hc
    split at hc
    · exact List.mem_cons_of_mem _ (takeVarChars_sub rest c hc)
    · exact hc

theorem takeVarName_sub : ∀ b : Bytes, ∀ c ∈ (takeVarName b).2, c ∈ b
  | [] => by simp [takeVarName]
  | x :: rest => by
    intro c hc
    simp only [takeVarName] at hc
    split at hc
    · exact List.mem_cons_of_mem _ hc
    · exact takeVarChars_sub _ c hc

theorem expandAux_plain (v : Vars) : ∀ fuel (b : Bytes), 36 ∉ b → expandAux v fuel b = b
  | 0, b, _ => by simp [expandAux]
  | fuel + 1, [], _ => by simp [expandAux]
  | fuel + 1, c :: rest, h => by
    have hc : c ≠ 36 := fun e => h (e ▸ List.mem_cons_self)
    have ih := expandAux_plain v fuel rest (fun hm => h (List.mem_cons_of_mem _ hm))
    unfold expandAux
    split
    · simp at *
    · simp at *
    · simp_all
    · simp_all
    · simp_all

theorem expandAux_from (v : Vars) : ∀ fuel (b : Bytes), ∀ c ∈ expandAux v fuel b,
    c ∈ b ∨ ∃ n val, v.lookup n = some val ∧ c ∈ val
  | 0, b, c, hc => by simp [expandAux] at hc; exact Or.inl hc
  | fuel + 1, b, c, hc => by
    unfold expandAux at hc
    split at hc
    · rename_i heq; cases heq
    · simp at hc
    · rename_i rest heq
      cases heq
      simp only at hc
      split at hc
      · rename_i r' val hr hl
        rcases List.mem_append.mp hc with h1 | h1
        · exact Or.inr ⟨_, _, hl, h1⟩
        · rcases expandAux_from v fuel r' c h1 with h2 | h2
          · refine Or.inl (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ?_))
            exact takeVarName_sub rest c (by rw [hr]; exact List.mem_cons_of_mem _ h2)
          · exact Or.inr h2
      · rcases List.mem_cons.mp hc with rfl | h1
        · exact Or.inl List.mem_cons_self
        rcases List.mem_cons.mp h1 with rfl | h1
        · exact Or.inl (List.mem_cons_of_mem _ List.mem_cons_self)
        rcases expandAux_from v fuel rest c h1 with h2 | h2
        · exact Or.inl (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h2))
        · exact Or.inr h2
    · rename_i rest _ heq
      cases heq
      simp only at hc
      split at hc
      · rename_i val hl
        split at hc
        · rcases List.mem_cons.mp hc with rfl | h1
          · exact Or.inl List.mem_cons_self
          rcases expandAux_from v fuel rest c h1 with h2 | h2
          · exact Or.inl (List.mem_cons_of_mem _ h2)
          · exact Or.inr h2
        · rcases List.mem_append.mp hc with h1 | h1
          · exact Or.inr ⟨_, _, hl, h1⟩
          · rcases expandAux_from v fuel _ c h1 with h2 | h2
            · exact Or.inl (List.mem_cons_of_mem _ (takeVarName_sub rest c h2))
            · exact Or.inr h2
      · rcases List.mem_cons.mp hc with rfl | h1
        · exact Or.inl List.mem_cons_self
        rcases expandAux_from v fuel rest c h1 with h2 | h2
        · exact Or.inl (List.mem_cons_of_mem _ h2)
        · exact Or.inr h2
    · rename_i x rest _ _ heq
      cases heq
      rcases List.mem_cons.mp hc with rfl | h1
      · exact Or.inl List.mem_cons_self
      rcases expandAux_from v fuel rest c h1 with h2 | h2
      · exact Or.inl (List.mem_cons_of_mem _ h2)
      · exact Or.inr h2

/-! ## Directory requests -/

/-- Does `stat` report a regular file? -/
def statFile : Option Kind → Bool
  | some (.file _ _) => true
  | _ => false

/-- Does `stat` report a directory? -/
def statDir : Option Kind → Bool
  | some .dir => true
  | _ => false

theorem serveDir_run (eff : Settings) (np : NPath) (base : Bytes) (segs : List Bytes)
    (o : Bytes → Option Kind) : ∀ idxs, (serveDir eff np base segs idxs).run o =
      if ((idxs.takeWhile (fun i => !(segOk i && statFile (o (base ++ joinSegs (segs ++ [i]))) ||
          i.head? == some 47))).any segOk && !statDir (o (base ++ joinSegs segs))) = true then .error 404
      else
      match idxs.find? (fun i => segOk i && statFile (o (base ++ joinSegs (segs ++ [i]))) ||
          i.head? == some 47) with
      | some i =>
        if i.head? == some 47 then
          (match normalizeDecoded i with
           | some np' => .internal np' none
           | none => .error 500)
        else .internal ⟨np.segs ++ [i], false⟩ none
      | none =>
        match o (base ++ joinSegs segs) with
        | some .dir => if eff.autoindex.getD false then .autoindex (base ++ joinSegs segs) else .error 403
        | _ => .error 404
  | [] => by
    simp only [serveDir, Step.run, List.find?_nil, List.takeWhile_nil, List.any_nil, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte]
    cases o (base ++ joinSegs segs) with
    | none => rfl
    | some k => cases k <;> rfl
  | idx :: rest => by
    have ih := serveDir_run eff np base segs o rest
    simp only [serveDir]
    by_cases hok : segOk idx = true
    · have h47 : (idx.head? == some 47) = false := beq_eq_false_iff_ne.mpr (segOk_head_ne idx hok)
      simp only [hok, ↓reduceIte, Step.run, List.find?_cons, List.takeWhile_cons, Bool.true_and, h47,
        Bool.or_false]
      rcases hk : o (base ++ joinSegs (segs ++ [idx])) with _ | ⟨s, m⟩ | _
      rotate_left
      · simp [statFile, h47]; rfl
      all_goals
        simp only [statFile, Step.run, List.any_cons, hok, Bool.true_or, Bool.true_and,
          Bool.false_eq_true, Bool.false_or, Bool.not_false]
        cases hd : o (base ++ joinSegs segs) with
        | none => simp [statDir, Step.run, hok]
        | some k =>
          cases k with
          | file s m => simp [statDir, Step.run, hok]
          | dir => simpa [statDir, statFile, hd] using ih
    · by_cases h47 : (idx.head? == some 47) = true
      · simp only [hok, h47, Bool.false_eq_true, ↓reduceIte, List.find?_cons, Bool.false_and,
          Bool.false_or, List.takeWhile_cons, Bool.not_true, List.any_nil]
        rcases absIndex_cases idx with ⟨np', hn, he⟩ | he <;> rw [he]
        · simp only [Step.run, hn]
        · have hn : normalizeDecoded idx = none := by
            unfold absIndex at he; revert he; cases normalizeDecoded idx <;> simp
          simp only [Step.run, hn]
      · simp only [hok, h47, Bool.false_eq_true, ↓reduceIte, List.find?_cons, Bool.false_and,
          Bool.false_or, List.takeWhile_cons, Bool.not_false, List.any_cons]
        exact ih

/-! ## MIME types -/

theorem extOf_lower (path : Bytes) : lowerB (extOf path) = extOf path := by
  unfold extOf
  simp only
  split
  · rfl
  · rfl
  · exact lowerB_idem _

/-! ## Ranges and file responses -/

/-! ## Hex digits and ETags -/

theorem hexDigit_ok : ∀ d, d < 16 →
    let c := (if d < 10 then 48 + d else 87 + d).toUInt8
    isDigit c = true ∨ (97 ≤ c ∧ c ≤ 102) := by
  decide +kernel

theorem hexDigitsB_go_chars : ∀ fuel n (acc : Bytes), ∀ c ∈ hexDigitsB.go fuel n acc,
    c ∈ acc ∨ isDigit c = true ∨ (97 ≤ c ∧ c ≤ 102)
  | 0, n, acc, c, hc => Or.inl hc
  | fuel + 1, n, acc, c, hc => by
    simp only [hexDigitsB.go] at hc
    have hd := hexDigit_ok (n % 16) (Nat.mod_lt _ (by decide))
    split at hc
    · rcases List.mem_cons.mp hc with rfl | h
      · exact Or.inr hd
      · exact Or.inl h
    · rcases hexDigitsB_go_chars fuel (n / 16) _ c hc with h | h
      · rcases List.mem_cons.mp h with rfl | h
        · exact Or.inr hd
        · exact Or.inl h
      · exact Or.inr h

theorem hexDigitsB_chars (n : Nat) : ∀ c ∈ hexDigitsB n, isDigit c = true ∨ (97 ≤ c ∧ c ≤ 102) := by
  intro c hc
  rcases hexDigitsB_go_chars _ _ _ c hc with h | h
  · simp at h
  · exact h

/-! ## Dates -/

theorem decDigits_len1 (n : Nat) (h : n < 10) : (decDigits n).length = 1 := by
  rw [decDigits_small n h]; rfl

theorem decDigits_len_succ (n : Nat) (h : 10 ≤ n) :
    (decDigits n).length = (decDigits (n / 10)).length + 1 := by
  rw [decDigits_step n h]; simp

theorem pad2_len (n : Nat) (h : n < 100) : (pad2 n).length = 2 := by
  unfold pad2
  split
  · simp [decDigits_len1 n (by omega)]
  · rw [decDigits_len_succ n (by omega), decDigits_len1 (n / 10) (by omega)]

theorem decDigits_len4 (n : Nat) (h1 : 1000 ≤ n) (h2 : n < 10000) : (decDigits n).length = 4 := by
  rw [decDigits_len_succ n (by omega), decDigits_len_succ (n / 10) (by omega),
    decDigits_len_succ (n / 10 / 10) (by omega), decDigits_len1 (n / 10 / 10 / 10) (by omega)]

theorem civil_bounds (days : Nat) (h : days < 2932897) :
    1 ≤ (civil days).2.1 ∧ (civil days).2.1 ≤ 12 ∧ 1 ≤ (civil days).2.2 ∧ (civil days).2.2 ≤ 31 ∧
      1600 ≤ (civil days).1 ∧ (civil days).1 ≤ 9999 := by
  simp only [civil]
  split <;> split <;> omega

theorem dayNames_len : ∀ i, i < 7 → (dayNames.getD i []).length = 3 := by decide

theorem monthNames_len : ∀ i, i < 12 → (monthNames.getD i []).length = 3 := by decide

theorem httpDate_length' (t : Int) (h0 : 0 ≤ t) (h1 : t < 253402300800) :
    (httpDate t).length = 29 := by
  have hs : t.toNat < 253402300800 := by omega
  have hc := civil_bounds (t.toNat / 86400) (by omega)
  unfold httpDate
  simp only [List.length_append, List.length_cons, List.length_nil,
    dayNames_len _ (Nat.mod_lt _ (by decide)), monthNames_len _ (by omega : (civil (t.toNat / 86400)).2.1 - 1 < 12),
    pad2_len _ (by omega : (civil (t.toNat / 86400)).2.2 < 100),
    decDigits_len4 _ (by omega : 1000 ≤ (civil (t.toNat / 86400)).1) (by omega),
    pad2_len (t.toNat % 86400 / 3600) (by omega), pad2_len (t.toNat % 86400 % 3600 / 60) (by omega),
    pad2_len (t.toNat % 86400 % 60) (by omega)]

/-! ## Links in listings -/

theorem segSafe_ne_pct_nat : ∀ n, n < 256 → segSafeByte n.toUInt8 = true → n ≠ 37 := by
  decide +kernel

theorem segSafe_ne_pct (c : UInt8) (h : segSafeByte c = true) : c ≠ 37 := by
  intro e
  have := segSafe_ne_pct_nat c.toNat c.toNat_lt (by simpa using h)
  subst e; exact this rfl

theorem percentDecode_percentEncodeSeg : ∀ b, percentDecode (percentEncodeSeg b) = some b
  | [] => rfl
  | c :: rest => by
    have ih := percentDecode_percentEncodeSeg rest
    unfold percentEncodeSeg
    split
    · rename_i hs
      rw [percentDecode_cons _ _ (segSafe_ne_pct c hs), ih]; rfl
    · have h1 : c.toNat / 16 < 16 := by have := c.toNat_lt; omega
      have h2 : c.toNat % 16 < 16 := Nat.mod_lt _ (by decide)
      simp only [percentDecode, bind, Option.bind, hexVal_hexUpper _ h1, hexVal_hexUpper _ h2, ih, pure]
      congr
      have : c.toNat / 16 * 16 + c.toNat % 16 = c.toNat := by omega
      rw [this]; simp

theorem segSafe_attr_ok_nat : ∀ n, n < 256 → segSafeByte n.toUInt8 = true →
    n ≠ 34 ∧ n ≠ 38 ∧ n ≠ 60 ∧ n ≠ 62 := by
  decide +kernel

theorem hexUpper_attr : ∀ n, n < 16 → hexUpper n ≠ 34 ∧ hexUpper n ≠ 38 ∧ hexUpper n ≠ 60 ∧ hexUpper n ≠ 62 := by
  decide +kernel

theorem percentEncodeSeg_attr (b : Bytes) : ∀ c ∈ percentEncodeSeg b, c ≠ 34 ∧ c ≠ 38 ∧ c ≠ 60 ∧ c ≠ 62 := by
  induction b with
  | nil => simp [percentEncodeSeg]
  | cons c rest ih =>
    intro x hx
    simp only [percentEncodeSeg] at hx
    split at hx
    · rename_i hc
      rcases List.mem_cons.mp hx with rfl | hx
      · have := segSafe_attr_ok_nat x.toNat x.toNat_lt (by simpa using hc)
        refine ⟨?_, ?_, ?_, ?_⟩ <;> intro e <;> subst e <;> simp at this
      · exact ih x hx
    · have h1 := hexUpper_attr (c.toNat / 16) (by have := c.toNat_lt; omega)
      have h2 := hexUpper_attr (c.toNat % 16) (Nat.mod_lt _ (by omega))
      simp only [List.mem_cons] at hx
      rcases hx with rfl | rfl | rfl | hx
      · decide
      · exact h1
      · exact h2
      · exact ih x hx

/-! ## Keep-alive -/

theorem keepAlive_iff' (r : Request) :
    r.keepAlive = true ↔
      let toks := ((headerVals r.headers b!"connection").map lowerB).flatMap
        fun v => (splitOnByte 44 v).map trimWS
      (r.minor = 1 ∧ b!"close" ∉ toks) ∨ (r.minor ≠ 1 ∧ b!"keep-alive" ∈ toks) := by
  unfold Request.keepAlive
  by_cases hm : r.minor = 1
  · simp [hm, List.mem_flatMap, List.any_eq_true]
  · simp [hm, List.mem_flatMap, List.any_eq_true]
    constructor
    · rintro ⟨x, hx, y, hy, he⟩; exact ⟨_, ⟨x, hx, rfl⟩, y, hy, he⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, y, hy, he⟩; exact ⟨x, hx, y, hy, he⟩

/-! ## Server selection -/

theorem wildFold_max (h : Bytes) : ∀ (l : List Server) (acc : Option (Server × Nat)) (b : Server) (k : Nat),
    (∀ b' k', acc = some (b', k') → k' = wildScore h b') →
    l.foldl (bestWildcard.wildStep h) acc = some (b, k) →
    k = wildScore h b ∧ (∀ s ∈ l, wildScore h s ≤ k) ∧ (∀ b' k', acc = some (b', k') → k' ≤ k)
  | [], acc, b, k, hinv, hf => by
    simp only [List.foldl_nil] at hf
    subst hf
    exact ⟨hinv b k rfl, by simp, fun b' k' e => by cases e; exact Nat.le_refl _⟩
  | x :: xs, acc, b, k, hinv, hf => by
    simp only [List.foldl_cons] at hf
    have hinv' : ∀ b' k', bestWildcard.wildStep h acc x = some (b', k') → k' = wildScore h b' := by
      intro b' k' e
      unfold bestWildcard.wildStep at e
      simp only at e
      split at e
      · exact hinv b' k' e
      · split at e
        · cases e; rfl
        · split at e
          · cases e; rfl
          · cases e; exact hinv _ _ rfl
    obtain ⟨hk, hall, hacc⟩ := wildFold_max h xs _ b k hinv' hf
    -- the step keeps the best so far and takes `x` only when it is better
    have hstep : wildScore h x ≤ k ∧ ∀ b' k', acc = some (b', k') → k' ≤ k := by
      unfold bestWildcard.wildStep at hacc
      simp only at hacc
      by_cases hz : wildScore h x = 0
      · simp only [hz, beq_self_eq_true, ↓reduceIte] at hacc
        exact ⟨by omega, hacc⟩
      · have hz' : (wildScore h x == 0) = false := by simpa using hz
        simp only [hz', Bool.false_eq_true, ↓reduceIte] at hacc
        cases acc with
        | none => exact ⟨hacc x _ rfl, fun _ _ e => by cases e⟩
        | some p =>
          obtain ⟨b0, kb⟩ := p
          simp only at hacc
          by_cases hlt : kb < wildScore h x
          · simp only [hlt, ↓reduceIte] at hacc
            have := hacc x _ rfl
            exact ⟨this, fun b' k' e => by cases e; omega⟩
          · simp only [hlt, ↓reduceIte] at hacc
            have := hacc b0 kb rfl
            exact ⟨by omega, fun b' k' e => by cases e; exact this⟩
    refine ⟨hk, ?_, hstep.2⟩
    intro s hs
    rcases List.mem_cons.mp hs with rfl | hs
    · exact hstep.1
    · exact hall s hs

theorem bestWildcard_max' (h : Bytes) (cands : List Server) (s : Server)
    (hb : bestWildcard h cands = some s) : ∀ s' ∈ cands, wildScore h s' ≤ wildScore h s := by
  unfold bestWildcard at hb
  cases hf : cands.foldl (bestWildcard.wildStep h) none with
  | none => simp [hf] at hb
  | some p =>
    obtain ⟨b, k⟩ := p
    simp only [hf, Option.map_some, Option.some.injEq] at hb
    subst hb
    obtain ⟨hk, hall, _⟩ := wildFold_max h cands none b k (fun _ _ e => by cases e) hf
    rw [← hk]; exact hall

/-! ## File responses -/

theorem rangeResponse_content (mime : Bytes) (size : Nat) (tag lm : Bytes) (rr : RangeRes)
    (hs : (rangeResponse mime size tag lm rr).status ≠ 416) (hm : ∀ ps, rr ≠ .multi ps) :
    (b!"Content-Type", mime) ∈ (rangeResponse mime size tag lm rr).headers ∧
    (b!"Last-Modified", lm) ∈ (rangeResponse mime size tag lm rr).headers ∧
    (b!"ETag", tag) ∈ (rangeResponse mime size tag lm rr).headers := by
  cases rr with
  | multi ps => exact absurd rfl (hm ps)
  | _ => simp_all [rangeResponse]

/-! ## Listing pages -/

/-- A byte that cannot start or end markup or an attribute: not `"`, `&`, `<`, `>`. -/
abbrev Inert (c : UInt8) : Prop := c ≠ 34 ∧ c ≠ 38 ∧ c ≠ 60 ∧ c ≠ 62

theorem inert_of_nat (P : UInt8 → Bool) (h : ∀ n, n < 256 → P n.toUInt8 = true →
    n ≠ 34 ∧ n ≠ 38 ∧ n ≠ 60 ∧ n ≠ 62) (c : UInt8) (hc : P c = true) : Inert c := by
  have := h c.toNat c.toNat_lt (by simpa using hc)
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro e <;> subst e <;> simp at this

theorem digit_inert (c : UInt8) (h : isDigit c = true) : Inert c :=
  inert_of_nat isDigit (by decide +kernel) c h

theorem decDigits_inert (n : Nat) : ∀ c ∈ decDigits n, Inert c := by
  intro c hc
  rcases decDigits_go_digits _ n [] c hc with h | h
  · simp at h
  · exact digit_inert c h

theorem pad2_inert (n : Nat) : ∀ c ∈ pad2 n, Inert c := by
  unfold pad2
  split
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · decide
    · exact decDigits_inert n c hc
  · exact decDigits_inert n

theorem monthNames_inert (i : Nat) : ∀ c ∈ monthNames.getD i [], Inert c := by
  by_cases hi : i < 12
  · have : ∀ i, i < 12 → ∀ c ∈ monthNames.getD i [], c ≠ 34 ∧ c ≠ 38 ∧ c ≠ 60 ∧ c ≠ 62 := by
      decide
    exact this i hi
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp [monthNames]; omega)]
    simp

theorem listingDate_inert (t : Int) : ∀ c ∈ listingDate t, Inert c := by
  intro c hc
  unfold listingDate at hc
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with ((((((((h | h) | h) | h) | h) | h) | h) | h) | h)
  · exact pad2_inert _ c h
  · subst h; decide
  · exact monthNames_inert _ c h
  · subst h; decide
  · exact decDigits_inert _ c h
  · subst h; decide
  · exact pad2_inert _ c h
  · subst h; decide
  · exact pad2_inert _ c h

theorem autoindexHref_inert (e : Entry) : ∀ c ∈ autoindexHref e, Inert c := by
  intro c hc
  unfold autoindexHref at hc
  rcases List.mem_append.mp hc with h | h
  · exact percentEncodeSeg_attr _ c h
  · split at h
    · simp at h; subst h; decide
    · simp at h

theorem autoindexPage_eq (uri : Bytes) (es : List Entry) :
    autoindexPage uri es =
      b!"<html>\r\n<head><title>" ++ b!"Index of " ++ htmlEscape uri ++
        b!"</title></head>\r\n<body>\r\n<h1>" ++ b!"Index of " ++
        htmlEscape uri ++ b!"</h1><hr><pre><a href=\"../\">../</a>\r\n" ++
        (((es.filter fun e => e.name.head? != some 46).mergeSort entryLe).map autoindexRow).flatten ++
        b!"</pre><hr></body>\r\n</html>\r\n" := by
  unfold autoindexPage
  simp only [List.append_assoc, List.flatMap_def]

theorem autoindexRow_shape (e : Entry) : ∃ shown tail, autoindexRow e =
    b!"<a href=\"" ++ autoindexHref e ++ b!"\">" ++ htmlEscape shown ++ b!"</a>" ++ tail ∧
    ∀ c ∈ tail, Inert c := by
  unfold autoindexRow
  simp only
  refine ⟨_, _, by simp only [List.append_assoc]; rfl, ?_⟩
  intro c hc
  simp only [List.mem_append] at hc
  rcases hc with h | h | h | h | h
  · rw [(List.mem_replicate.mp h).2]; decide
  · exact listingDate_inert _ c h
  · rw [(List.mem_replicate.mp h).2]; decide
  · split at h
    · simp at h; subst h; decide
    · exact decDigits_inert _ c h
  · simp [crlf] at h; rcases h with rfl | rfl <;> decide

/-! ## P3: numbers, hex, whitespace, targets -/

theorem digit_val_le : ∀ n, n < 256 → isDigit n.toUInt8 = true → n.toUInt8.toNat - 48 ≤ 9 := by
  decide +kernel

theorem foldl_digits_lt : ∀ (l : Bytes) (acc k : Nat), (∀ c ∈ l, isDigit c = true) → acc < 10 ^ k →
    l.foldl (fun acc c => acc * 10 + (c.toNat - 48)) acc < 10 ^ (k + l.length)
  | [], acc, k, _, h => by simpa using h
  | c :: l, acc, k, hd, h => by
    have hc : c.toNat - 48 ≤ 9 := by
      have := digit_val_le c.toNat c.toNat_lt (by simpa using hd c List.mem_cons_self)
      simpa using this
    simp only [List.foldl_cons, List.length_cons]
    have := foldl_digits_lt l (acc * 10 + (c.toNat - 48)) (k + 1)
      (fun x hx => hd x (List.mem_cons_of_mem _ hx)) (by rw [Nat.pow_succ]; omega)
    rwa [show k + 1 + l.length = k + (l.length + 1) by omega] at this

theorem parseNat_some_iff' (b : Bytes) (n : Nat) :
    parseNat? b = some n ↔ (b ≠ [] ∧ b.length ≤ 18 ∧ ∀ c ∈ b, isDigit c = true) ∧
      b.foldl (fun acc c => acc * 10 + (c.toNat - 48)) 0 = n := by
  unfold parseNat?
  constructor
  · intro h
    split at h
    · cases h
    · rename_i hb
      simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hb
      obtain ⟨⟨h1, h2⟩, h3⟩ := hb
      cases h
      refine ⟨⟨fun e => by subst e; simp at h1, by simpa using h2, fun c hc => ?_⟩, rfl⟩
      have := List.all_eq_true.mp (by simpa using h3) c hc
      simpa using this
  · rintro ⟨⟨h1, h2, h3⟩, rfl⟩
    have he : b.isEmpty = false := by cases b <;> simp_all
    have hl : ¬ b.length > 18 := by omega
    have ha : b.all isDigit = true := List.all_eq_true.mpr h3
    simp [he, hl, ha]

theorem parseNat_lt' (b : Bytes) (n : Nat) (h : parseNat? b = some n) : n < 10 ^ 18 := by
  obtain ⟨⟨_, hl, hd⟩, rfl⟩ := (parseNat_some_iff' b n).mp h
  have := foldl_digits_lt b 0 0 hd (by decide)
  have h2 : 10 ^ (0 + b.length) ≤ 10 ^ 18 := Nat.pow_le_pow_right (by decide) (by omega)
  omega

theorem hexVal_lt_nat : ∀ n, n < 256 → ∀ v, hexVal? n.toUInt8 = some v → v < 16 := by
  decide +kernel

theorem hexVal_lt' (c : UInt8) (v : Nat) (h : hexVal? c = some v) : v < 16 := by
  exact hexVal_lt_nat c.toNat c.toNat_lt v (by simpa using h)

/-! ### Hex digits read back -/

theorem hexDigitsB_go_acc : ∀ fuel n (acc : Bytes), n < fuel →
    hexDigitsB.go fuel n acc = hexDigitsB.go fuel n [] ++ acc
  | 0, _, _, h => by omega
  | fuel + 1, n, acc, h => by
    simp only [hexDigitsB.go]
    split
    · simp
    · rw [hexDigitsB_go_acc fuel (n / 16) _ (by omega), hexDigitsB_go_acc fuel (n / 16) [_] (by omega)]
      simp

theorem hexDigitsB_go_fuel : ∀ fuel fuel' n (acc : Bytes), n < fuel → n < fuel' →
    hexDigitsB.go fuel n acc = hexDigitsB.go fuel' n acc
  | 0, _, _, _, h, _ => by omega
  | _, 0, _, _, _, h => by omega
  | fuel + 1, fuel' + 1, n, acc, h, h' => by
    simp only [hexDigitsB.go]
    split
    · rfl
    · exact hexDigitsB_go_fuel fuel fuel' (n / 16) _ (by omega) (by omega)

/-- The hex digit of `d < 16` as `hexDigitsB` writes it. -/
def hexDigitB (d : Nat) : UInt8 := (if d < 10 then 48 + d else 87 + d).toUInt8

theorem hexDigitsB_small (n : Nat) (h : n < 16) : hexDigitsB n = [hexDigitB (n % 16)] := by
  simp [hexDigitsB, hexDigitsB.go, h, hexDigitB]

theorem hexDigitsB_step (n : Nat) (h : 16 ≤ n) :
    hexDigitsB n = hexDigitsB (n / 16) ++ [hexDigitB (n % 16)] := by
  have hn : ¬ n < 16 := by omega
  have e : hexDigitsB n = hexDigitsB.go n (n / 16) [hexDigitB (n % 16)] := by
    show hexDigitsB.go (n + 1) n [] = _
    simp only [hexDigitsB.go, hn, ↓reduceIte, hexDigitB]
  rw [e, hexDigitsB_go_acc _ _ _ (by omega),
    hexDigitsB_go_fuel n (n / 16 + 1) (n / 16) [] (by omega) (by omega)]
  rfl

theorem hexDigitB_val : ∀ d, d < 16 → hexVal? (hexDigitB d) = some d ∧ hexDigitB d ≠ 45 := by
  decide +kernel

/-- `hexDigitsB` read back with `hexVal?`. -/
def hexValue (b : Bytes) : Nat := b.foldl (fun acc c => acc * 16 + (hexVal? c).getD 0) 0

theorem hexValue_hexDigitsB : ∀ n, hexValue (hexDigitsB n) = n ∧ 45 ∉ hexDigitsB n
  | n => by
    have hd := hexDigitB_val (n % 16) (Nat.mod_lt _ (by decide))
    by_cases h : n < 16
    · rw [hexDigitsB_small n h]
      refine ⟨?_, by simp [hd.2.symm]⟩
      simp [hexValue, hd.1]; omega
    · have ih := hexValue_hexDigitsB (n / 16)
      rw [hexDigitsB_step n (by omega)]
      refine ⟨?_, ?_⟩
      · unfold hexValue at ih ⊢
        rw [List.foldl_append, ih.1]; simp [hd.1]; omega
      · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or]
        exact ⟨ih.2, hd.2.symm⟩
termination_by n => n
decreasing_by omega

theorem hexDigitsB_inj' (a b : Nat) (h : hexDigitsB a = hexDigitsB b) : a = b := by
  have ha := (hexValue_hexDigitsB a).1
  have hb := (hexValue_hexDigitsB b).1
  rw [h] at ha; omega

theorem append_sep_inj (sep : UInt8) : ∀ (a b a' b' : Bytes), sep ∉ a → sep ∉ a' →
    a ++ sep :: b = a' ++ sep :: b' → a = a' ∧ b = b'
  | [], b, [], b', _, _, h => by simpa using h
  | [], b, x :: a', b', _, h', h => by
    simp at h; exact absurd (h.1 ▸ List.mem_cons_self) h'
  | x :: a, b, [], b', h1, _, h => by
    simp at h; exact absurd (h.1 ▸ List.mem_cons_self) h1
  | x :: a, b, y :: a', b', h1, h2, h => by
    simp only [List.cons_append, List.cons.injEq] at h
    obtain ⟨rfl, h⟩ := h
    have := append_sep_inj sep a b a' b' (fun hm => h1 (List.mem_cons_of_mem _ hm))
      (fun hm => h2 (List.mem_cons_of_mem _ hm)) h
    exact ⟨by rw [this.1], this.2⟩

theorem etag_inj' (s s' : Nat) (m m' : Int) (h : etag s m = etag s' m') :
    s = s' ∧ m.toNat = m'.toNat := by
  unfold etag at h
  simp only [List.singleton_append, List.cons_append, List.append_assoc, List.cons.injEq,
    true_and] at h
  obtain ⟨h1, h2⟩ := append_sep_inj 45 _ _ _ _ (hexValue_hexDigitsB _).2 (hexValue_hexDigitsB _).2 h
  refine ⟨hexDigitsB_inj' _ _ ?_, hexDigitsB_inj' _ _ h1⟩
  have := congrArg List.dropLast h2
  simpa using this

/-! ### Whitespace -/

theorem dropWhile_head (p : UInt8 → Bool) : ∀ (l : Bytes) (c : UInt8),
    (l.dropWhile p).head? = some c → p c = false
  | [], c, h => by simp at h
  | x :: l, c, h => by
    simp only [List.dropWhile_cons] at h
    split at h
    · exact dropWhile_head p l c h
    · rename_i hx; simp at h; subst h; simpa using hx

theorem takeWhile_all (p : UInt8 → Bool) : ∀ (l : Bytes) (c : UInt8), c ∈ l.takeWhile p → p c = true
  | [], c, h => by simp at h
  | x :: l, c, h => by
    simp only [List.takeWhile_cons] at h
    split at h
    · rename_i hx
      rcases List.mem_cons.mp h with rfl | h
      · exact hx
      · exact takeWhile_all p l c h
    · simp at h

theorem trimWS_spec' (b : Bytes) :
    (∀ c, (trimWS b).head? = some c → isWS c = false) ∧
    (∀ c, (trimWS b).getLast? = some c → isWS c = false) ∧
    ∃ pre suf, b = pre ++ trimWS b ++ suf ∧ (∀ c ∈ pre, isWS c = true) ∧ (∀ c ∈ suf, isWS c = true) := by
  unfold trimWS
  generalize hd : b.dropWhile isWS = d1
  generalize hr : d1.reverse.dropWhile isWS = r
  have hd1 : b = b.takeWhile isWS ++ d1 := by rw [← hd, List.takeWhile_append_dropWhile]
  have hr1 : d1.reverse = d1.reverse.takeWhile isWS ++ r := by rw [← hr, List.takeWhile_append_dropWhile]
  have hd1' : d1 = r.reverse ++ (d1.reverse.takeWhile isWS).reverse := by
    have := congrArg List.reverse hr1
    simpa using this
  refine ⟨?_, ?_, ?_⟩
  · intro c hc
    cases r with
    | nil => simp at hc
    | cons x xs =>
      have : d1.head? = some c := by
        rw [hd1']
        simp only [List.reverse_cons, List.append_assoc, List.singleton_append, List.head?_append,
          List.head?_cons] at hc ⊢
        exact hc
      rw [← hd] at this
      exact dropWhile_head isWS b c this
  · intro c hc
    rw [List.getLast?_reverse] at hc
    rw [← hr] at hc
    exact dropWhile_head isWS _ c hc
  · refine ⟨b.takeWhile isWS, (d1.reverse.takeWhile isWS).reverse, ?_, ?_, ?_⟩
    · rw [List.append_assoc, ← hd1']; exact hd1
    · intro c hc; exact takeWhile_all isWS _ c hc
    · intro c hc; exact takeWhile_all isWS _ c (List.mem_reverse.mp hc)

/-! ### Request-target length -/

theorem parseTarget_len (t : Bytes) (x : Option Bytes × Bytes × Option Bytes)
    (h : parseTarget t = .ok x) : t.length ≤ maxTarget := by
  unfold parseTarget at h
  split at h
  · cases h
  · omega
