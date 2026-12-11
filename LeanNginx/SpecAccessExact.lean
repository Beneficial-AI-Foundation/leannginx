import LeanNginx.SpecServe
/-!
# The served file's path: not a directory path, made of safe segments

`routeAuth_file_authorized` (R14) and `serveRequest_file_authorized` (R29) say a served file is
the file of *some* path that selects the same location. Here that path is pinned down: it is not a
directory path (`dir = false`), so `location = /x` and `$`-anchored regex locations are covered
as written, and its segments are safe; in one routing step it is the request's own path or a
`try_files` entry (normalised, so safe), and over the whole loop every hop's path is safe.
-/

set_option linter.unusedSimpArgs false

namespace LeanNginx.Spec
open LeanNginx LeanNginx.Proofs

/-- A file served by `try_files` is the file of a normalised entry path that is not a directory
path and that `own` accepts. -/
theorem tryFiles_file_exact (l : Location) (eff : Settings) (v : Vars) (q : Option Bytes)
    (own guarded : NPath → Bool) (o : Bytes → Option Kind) :
    ∀ items p size mtime, (tryFiles l eff v q own guarded items).run o = .file p size mtime →
      ∃ np', np'.dir = false ∧ (∀ s ∈ np'.segs, Safe s) ∧ own np' = true ∧ FileOf l eff np' p
  | [], p, size, mtime, h => by simp [tryFiles, Step.run] at h
  | [last], p, size, mtime, h => by
    simp only [tryFiles] at h
    split at h
    · simp [Step.run] at h
    · split at h <;> simp [Step.run] at h
  | item :: r :: rs, p, size, mtime, h => by
    have ih := tryFiles_file_exact l eff v q own guarded o (r :: rs) p size mtime
    simp only [tryFiles] at h
    split at h
    · exact ih h
    · rename_i np hnd
      split at h
      · exact ih h
      · rename_i base segs ht
        split at h
        · simp [Step.run] at h
        simp only [Step.run] at h
        revert h
        generalize o _ = res
        intro h
        rcases res with _ | ⟨_, _⟩ | _ <;> simp only at h
        · exact ih h
        · split at h
          · exact ih h
          · rename_i hdir
            split at h
            · rename_i hown
              simp only [Step.run, Action.file.injEq] at h
              exact ⟨np, by simpa using hdir, normalizeDecoded_safe _ np hnd, hown, base, segs, ht,
                h.1.symm⟩
            · simp [Step.run] at h
        · split at h
          · split at h
            · exact absurd h (serveDir_ne_file _ _ _ _ o _ p size mtime)
            · simp [Step.run] at h
          · exact ih h

/-- Without `try_files`, a file is served only for a path that is not a directory path. -/
theorem serveStatic_file_exact (l : Location) (eff : Settings) (np : NPath) (q : Option Bytes)
    (o : Bytes → Option Kind) (p : Bytes) (size : Nat) (mtime : Int)
    (h : (serveStatic l eff np q).run o = .file p size mtime) : np.dir = false ∧ FileOf l eff np p := by
  unfold serveStatic at h
  split at h
  · simp [Step.run] at h
  · rename_i base segs ht
    split at h
    · exact absurd h (serveDir_ne_file _ _ _ _ o _ p size mtime)
    · rename_i hdir
      simp only [Step.run] at h
      revert h
      generalize o _ = res
      intro h
      rcases res with _ | ⟨_, _⟩ | _ <;> simp [Step.run] at h
      exact ⟨by simpa using hdir, base, segs, ht, h.1.symm⟩

/-- What `route` serves is the file, in the selected location, of a path that is not a directory
path, selects that same location, and is the request's path or made of safe segments. -/
theorem route_file_exact (h : HttpConf) (sv : Server) (req : Request) (v : Vars) (np : NPath)
    (o : Bytes → Option Kind) (p : Bytes) (size : Nat) (mtime : Int)
    (hr : (route h sv req v np).run o = .file p size mtime) :
    let l := (selectLocation sv.locations np.uri).getD defaultLocation
    ∃ np', np'.dir = false ∧ (np' = np ∨ ∀ s ∈ np'.segs, Safe s) ∧
      (selectLocation sv.locations np'.uri).getD defaultLocation = l ∧
      FileOf l (effective h sv l) np' p := by
  intro l
  unfold route at hr
  split at hr
  · exact absurd hr (retAction_ne_file _ _ _ _ _)
  · simp only at hr
    split at hr
    · exact absurd hr (retAction_ne_file _ _ _ _ _)
    · split at hr <;> (try split at hr) <;> simp [Step.run, proxyTo_eq] at hr
    · split at hr
      · simp [Step.run] at hr
      · split at hr
        · obtain ⟨np', hd, hs, hown, hf⟩ := tryFiles_file_exact _ _ _ _ _ _ o _ p size mtime hr
          exact ⟨np', hd, .inr hs, by simpa using hown, hf⟩
        · obtain ⟨hd, hf⟩ := serveStatic_file_exact _ _ _ _ o p size mtime hr
          exact ⟨np, hd, .inl rfl, rfl, hf⟩

/-- **R14, exact witness.** If routing behind `auth_basic` serves a file, it is the file of a path
that is not a directory path, is the request's own path or made of safe segments, and selects the
same location as the request; that location's check passed. -/
theorem routeAuth_file_exact (h : HttpConf) (sv : Server) (req : Request) (v : Vars)
    (np : NPath) (users : Bytes → List (Bytes × Bytes)) (authz : Option Bytes)
    (o : Bytes → Option Kind) (p : Bytes) (size : Nat) (mtime : Int)
    (hr : (routeAuth h sv req v np users authz).run o = .file p size mtime) :
    let l := (selectLocation sv.locations np.uri).getD defaultLocation
    ∃ np', np'.dir = false ∧ (np' = np ∨ ∀ s ∈ np'.segs, Safe s) ∧
      (selectLocation sv.locations np'.uri).getD defaultLocation = l ∧
      FileOf l (effective h sv l) np' p ∧ authDenied (effective h sv l) users authz = false := by
  intro l
  have hauth := (routeAuth_content_checks h sv req v np users authz o (by rw [hr]; rfl)).2
  rcases routeAuth_cases h sv req v np users authz with h403 | h401 | hroute
  · rw [h403] at hr; simp [Step.run] at hr
  · rw [h401] at hr; simp [Step.run] at hr
  · rw [hroute] at hr
    obtain ⟨np', hd, hs, hsel, hf⟩ := route_file_exact h sv req v np o p size mtime hr
    exact ⟨np', hd, hs, hsel, hf, hauth⟩

/-- Every hop of the loop, from a safe path, routes a safe path; a final content answer is one
hop's `routeAuth` answer on such a path. -/
theorem serveLoop_source_safe (c : ServeCtx) (o : Bytes → Option Kind) (a : Action) :
    ∀ fuel np q m e (f : Final), (∀ s ∈ np.segs, Safe s) →
      (serveLoop c fuel np q m e).run o = f → f.source = some a →
      ∃ np' q' m', (∀ s ∈ np'.segs, Safe s) ∧ (c.hop np' q' m').run o = a ∧
        ∀ p size mtime eff err, f = .file p size mtime eff err → eff = c.eff np'
  | 0, np, q, m, e, f, _, hf, hs => by
    simp only [serveLoop, SStep.run] at hf; subst hf; simp [Final.source] at hs
  | fuel + 1, np, q, m, e, f, hnp, hf, hs => by
    simp only [serveLoop] at hf
    split at hf
    · simp only [SStep.run] at hf; subst hf; simp [Final.source] at hs
    rw [run_andThen] at hf
    generalize hb : (c.hopAt np q m (fuel + 1)).run o = b at hf
    have hsafe : b.RedirectSafe := by
      rw [← hb]
      exact redirectsSafe_run o _ (hopAt_confined c np q m (fuel + 1) hnp).2
    split at hf
    · rename_i f' hh
      simp only [SStep.run] at hf; subst hf
      rcases hopOf_final_source c np q m e b f' hh with h0 | h1
      · rw [h0] at hs; simp at hs
      · rw [h1] at hs; simp only [Option.some.injEq] at hs; subst hs
        have hb' : (c.hop np q m).run o = b := by
          rcases hopAt_cases c np q m (fuel + 1) with ⟨code, he⟩ | he
          · rw [he] at hb; simp only [Step.run] at hb; subst hb
            exact absurd h1 (source_ne_error f' code)
          · rw [he] at hb; exact hb
        refine ⟨np, q, m, hnp, hb', ?_⟩
        intro p size mtime eff err hfile
        subst hfile
        exact (hopOf_final_file c np q m e b p size mtime eff err hh).2.1
    · rename_i np' q' m' e' hh
      exact serveLoop_source_safe c o a fuel np' q' m' e' f
        (hopOf_again_safe c np q m e b np' q' m' e' hh hsafe) hf hs

/-- **R29 part 1, exact witness.** If `serveRequest` answers with a file, it is the file of a path
of safe segments that is not a directory path, in the location that path selects, whose check
passed, sent with that location's settings. -/
theorem serveRequest_file_exact (h : HttpConf) (port : Nat) (req : Request)
    (vars : Server → Vars) (users : Bytes → List (Bytes × Bytes)) (o : Bytes → Option Kind)
    (p : Bytes) (size : Nat) (mtime : Int) (eff : Settings) (err : Option (Nat × List (Bytes × Bytes)))
    (hr : (serveRequest h port req vars users).run o = .file p size mtime eff err) :
    ∃ sv np', selectServer h.servers port req.host = some sv ∧ np'.dir = false ∧
      (∀ s ∈ np'.segs, Safe s) ∧
      (let l := (selectLocation sv.locations np'.uri).getD defaultLocation
       FileOf l (effective h sv l) np' p ∧
       authDenied (effective h sv l) users (header? req.headers b!"authorization") = false ∧
       eff = effective h sv l) := by
  unfold serveRequest at hr
  split at hr
  · simp [SStep.run, errorFinal] at hr
  · rename_i sv hsv
    split at hr
    · simp [SStep.run, errorFinal] at hr
    · rename_i np hnp
      obtain ⟨np₁, q₁, m₁, hs₁, hhop, heff⟩ := serveLoop_source_safe _ o (.file p size mtime) _ _ _ _ _ _
        (normalizePath_safe _ np hnp) hr rfl
      obtain ⟨np', hd, hor, hsel, hfile, hauth⟩ :=
        routeAuth_file_exact h sv _ _ np₁ users _ o p size mtime hhop
      have hs' : ∀ s ∈ np'.segs, Safe s := by
        rcases hor with rfl | h
        · exact hs₁
        · exact h
      refine ⟨sv, np', hsv, hd, hs', ?_, ?_, ?_⟩
      · rw [hsel]; exact hfile
      · rw [hsel]; exact hauth
      · rw [hsel]; exact heff _ _ _ _ _ rfl

/-! ## The error an `error_page` file answers comes from a hop -/

/-- A pending error (code and extra headers) was raised by a hop: some safe path's `routeAuth`
answered that code, and the headers are that path's location's (`errorExtraHeaders`). -/
def ErrHop (c : ServeCtx) (o : Bytes → Option Kind) (e : Option (Nat × List (Bytes × Bytes))) : Prop :=
  ∀ code ex, e = some (code, ex) → ∃ np q m, (∀ s ∈ np.segs, Safe s) ∧
    ((c.hop np q m).run o = .error code ∨ ∃ n, c.v0.gates.refusedAt n = some code) ∧
    ex = errorExtraHeaders (c.eff np) code

/-- An error of hop `n`'s program is the error of `hop`, or the refusal its limit decided. -/
theorem hopAt_run_error (c : ServeCtx) (np : NPath) (q : Option Bytes) (m : Bytes) (n : Nat)
    (o : Bytes → Option Kind) (code : Nat) (h : (c.hopAt np q m n).run o = .error code) :
    (c.hop np q m).run o = .error code ∨ ∃ n, c.v0.gates.refusedAt n = some code := by
  unfold ServeCtx.hopAt at h
  cases hg : c.gate np n with
  | refuse c' =>
    rw [hg] at h
    simp only [Step.run, Action.error.injEq] at h
    subst h
    right
    refine ⟨n, ?_⟩
    unfold ServeCtx.gate gateAt at hg
    split at hg
    · rename_i c'' hc
      cases hg
      exact hc
    · split at hg <;> cases hg
  | ask => rw [hg] at h; exact .inl h
  | go => rw [hg] at h; exact .inl h

theorem hopOf_again_errHop (c : ServeCtx) (o : Bytes → Option Kind) (np : NPath) (q : Option Bytes)
    (m : Bytes) (e : Option (Nat × List (Bytes × Bytes))) (a : Action) (np' : NPath)
    (q' : Option Bytes) (m' : Bytes) (e' : Option (Nat × List (Bytes × Bytes)))
    (n : Nat) (ha : (c.hopAt np q m n).run o = a) (hnp : ∀ s ∈ np.segs, Safe s)
    (hi : ErrHop c o e) (h : hopOf c np q m e a = .again np' q' m' e') : ErrHop c o e' := by
  cases a with
  | internal n qq => simp only [hopOf, Hop.again.injEq] at h; rw [← h.2.2.2]; exact hi
  | error code =>
    simp only [hopOf] at h
    split at h
    · split at h
      · simp at h
      · split at h
        · simp only [Hop.again.injEq] at h
          rw [← h.2.2.2]
          intro code' ex hex
          simp only [Option.some.injEq, Prod.mk.injEq] at hex
          obtain ⟨hc, hx⟩ := hex; subst hc hx
          exact ⟨np, q, m, hnp, hopAt_run_error c np q m n o _ ha, rfl⟩
        · simp at h
    · simp at h
    · simp at h
  | autoindex d => simp only [hopOf] at h; split at h <;> simp at h
  | file p s t => simp [hopOf] at h
  | redirect cd l => simp [hopOf] at h
  | text cd t => simp [hopOf] at h
  | close => simp [hopOf] at h
  | proxy up t => simp [hopOf] at h

theorem serveLoop_errHop (c : ServeCtx) (o : Bytes → Option Kind) :
    ∀ fuel np q m e, (∀ s ∈ np.segs, Safe s) → ErrHop c o e →
      ∀ p size mtime eff code ex,
        (serveLoop c fuel np q m e).run o = .file p size mtime eff (some (code, ex)) →
        ∃ np' q' m', (∀ s ∈ np'.segs, Safe s) ∧
          ((c.hop np' q' m').run o = .error code ∨ ∃ n, c.v0.gates.refusedAt n = some code) ∧
          ex = errorExtraHeaders (c.eff np') code
  | 0, np, q, m, e, _, _, p, size, mtime, eff, code, ex, hf => by
    simp [serveLoop, SStep.run] at hf
  | fuel + 1, np, q, m, e, hnp, hi, p, size, mtime, eff, code, ex, hf => by
    simp only [serveLoop] at hf
    split at hf
    · simp [SStep.run] at hf
    rw [run_andThen] at hf
    generalize hb : (c.hopAt np q m (fuel + 1)).run o = b at hf
    have hsafe : b.RedirectSafe := by
      rw [← hb]
      exact redirectsSafe_run o _ (hopAt_confined c np q m (fuel + 1) hnp).2
    split at hf
    · rename_i f' hh
      simp only [SStep.run] at hf; subst hf
      obtain ⟨-, -, he⟩ := hopOf_final_file c np q m e b p size mtime eff _ hh
      exact hi code ex he.symm
    · rename_i np' q' m' e' hh
      exact serveLoop_errHop c o fuel np' q' m' e'
        (hopOf_again_safe c np q m e b np' q' m' e' hh hsafe)
        (hopOf_again_errHop c o np q m e b np' q' m' e' (fuel + 1) hb hnp hi hh) p size mtime eff code ex hf

/-- **R32, the error's own location.** An `error_page` file sent for an error carries the extra
headers of the location that raised it: some hop on a path of safe segments, of the request's
server, answered that error code, and the headers are that path's location's. -/
theorem serveRequest_errorPage_hop (h : HttpConf) (port : Nat) (req : Request)
    (vars : Server → Vars) (users : Bytes → List (Bytes × Bytes)) (o : Bytes → Option Kind)
    (p : Bytes) (size : Nat) (mtime : Int) (eff : Settings) (code : Nat) (ex : List (Bytes × Bytes))
    (hr : (serveRequest h port req vars users).run o = .file p size mtime eff (some (code, ex))) :
    ∃ sv np req' v', selectServer h.servers port req.host = some sv ∧ (∀ s ∈ np.segs, Safe s) ∧
      ((routeAuth h sv req' v' np users (header? req.headers b!"authorization")).run o = .error code ∨
        ∃ n, (vars sv).gates.refusedAt n = some code) ∧
      ex = errorExtraHeaders
        (effective h sv ((selectLocation sv.locations np.uri).getD defaultLocation)) code := by
  unfold serveRequest at hr
  split at hr
  · simp [SStep.run, errorFinal] at hr
  · rename_i sv hsv
    split at hr
    · simp [SStep.run, errorFinal] at hr
    · rename_i np₀ hnp₀
      obtain ⟨np, q, m, hs, hhop, hex⟩ := serveLoop_errHop _ o _ _ _ _ _
        (normalizePath_safe _ np₀ hnp₀) (fun _ _ h => by cases h) p size mtime eff code ex hr
      exact ⟨sv, np, _, _, hsv, hs, hhop, hex⟩

end LeanNginx.Spec
