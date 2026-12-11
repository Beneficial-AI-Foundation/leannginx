import LeanNginx.Spec
import LeanNginx.Serve
import LeanNginx.Proxy
/-! Lemmas about the serve loop (`serveLoop`): internal redirects and `error_page` hops. At the end,
models of the shell's loops (`pipeline`, `chunkLoop`, `RelaySt.run`) that `SpecConn.lean` states
the connection loop's guarantees with. -/

set_option linter.unusedSimpArgs false

namespace LeanNginx

/-- What a final answer touches on disk: the file or directory of its source action. -/
def Final.Touches (P : Bytes → Prop) (f : Final) : Prop :=
  match f.source with
  | some a => a.Touches P
  | none => True

/-- Every path a serve program asks about, serves or lists satisfies `P`, whatever the answers. -/
def SStep.Confined (P : Bytes → Prop) : SStep → Prop
  | .done f => f.Touches P
  | .stat p k => P p ∧ ∀ r, (k r).Confined P

/-- A path is in the tree of some location: below its directory, for a path of safe segments that
selects it. -/
def ServeCtx.InTree (c : ServeCtx) (p : Bytes) : Prop :=
  ∃ np : NPath, (∀ s ∈ np.segs, Safe s) ∧ Under (baseOf (c.loc np) (c.eff np)) p

namespace Proofs

theorem run_andThen (o : Bytes → Option Kind) (f : Action → SStep) :
    ∀ s : Step, (s.andThen f).run o = (f (s.run o)).run o
  | .done a => rfl
  | .stat p k => by
    simp only [Step.andThen, SStep.run, Step.run]
    exact run_andThen o f (k (o p))

theorem confined_done (P : Bytes → Prop) (a : Action) : Step.Confined P (.done a) ↔ a.Touches P := by
  cases a <;> simp [Step.Confined, Action.Touches]

theorem confined_mono (P Q : Bytes → Prop) (hPQ : ∀ p, P p → Q p) :
    ∀ s : Step, s.Confined P → s.Confined Q
  | .done a, h => by
    rw [confined_done] at h ⊢
    cases a <;> simp_all [Action.Touches]
  | .stat p k, h => ⟨hPQ p h.1, fun r => confined_mono P Q hPQ (k r) (h.2 r)⟩

theorem andThen_confined (P : Bytes → Prop) (f : Action → SStep)
    (hf : ∀ a, a.Touches P → a.RedirectSafe → (f a).Confined P) :
    ∀ s : Step, s.Confined P → s.RedirectsSafe → (s.andThen f).Confined P
  | .done a, hc, hr => by
    rw [confined_done] at hc
    exact hf a hc hr
  | .stat p k, hc, hr => ⟨hc.1, fun r => andThen_confined P f hf (k r) (hc.2 r) (hr r)⟩

theorem routeAuth_confined (h : HttpConf) (sv : Server) (req : Request) (v : Vars) (np : NPath)
    (users : Bytes → List (Bytes × Bytes)) (authz : Option Bytes) (hnp : ∀ s ∈ np.segs, Safe s) :
    let l := (selectLocation sv.locations np.uri).getD defaultLocation
    (routeAuth h sv req v np users authz).Confined (Under (baseOf l (effective h sv l))) ∧
      (routeAuth h sv req v np users authz).RedirectsSafe := by
  intro l
  rcases Spec.routeAuth_cases h sv req v np users authz with h403 | h401 | hr
  · rw [h403]; simp [Step.Confined, Step.RedirectsSafe, Action.RedirectSafe]
  · rw [h401]; simp [Step.Confined, Step.RedirectsSafe, Action.RedirectSafe]
  · rw [hr]; exact ⟨route_confined' h sv req v np hnp, route_redirects' h sv req v np hnp⟩

/-- A hop that continues goes to a path of safe segments. -/
theorem hopOf_again_safe (c : ServeCtx) (np : NPath) (q : Option Bytes) (m : Bytes)
    (e : Option (Nat × List (Bytes × Bytes))) (a : Action) (np' : NPath) (q' : Option Bytes)
    (m' : Bytes) (e' : Option (Nat × List (Bytes × Bytes)))
    (h : hopOf c np q m e a = .again np' q' m' e') (ha : a.RedirectSafe) : ∀ s ∈ np'.segs, Safe s := by
  cases a with
  | internal n qq =>
    simp only [hopOf, Hop.again.injEq] at h
    rw [← h.1]; exact ha
  | error code =>
    simp only [hopOf] at h
    split at h
    · split at h
      · simp at h
      · split at h
        · rename_i np₂ q₂ ht
          simp only [Hop.again.injEq] at h
          rw [← h.1]; exact internalTarget_safe _ _ _ ht
        · simp at h
    · simp at h
    · simp at h
  | autoindex d => simp only [hopOf] at h; split at h <;> simp at h
  | file p s t => simp [hopOf] at h
  | redirect cd l => simp [hopOf] at h
  | text cd t => simp [hopOf] at h
  | close => simp [hopOf] at h
  | proxy up t => simp [hopOf] at h

/-- A final answer of a hop hands out at most the hop's own action. -/
theorem hopOf_final_source (c : ServeCtx) (np : NPath) (q : Option Bytes) (m : Bytes)
    (e : Option (Nat × List (Bytes × Bytes))) (a : Action) (f : Final)
    (h : hopOf c np q m e a = .final f) : f.source = none ∨ f.source = some a := by
  cases a with
  | internal n qq => simp [hopOf] at h
  | error code =>
    simp only [hopOf] at h
    left
    split at h
    · split at h
      · simp only [Hop.final.injEq] at h; rw [← h]; rfl
      · split at h
        · simp at h
        · simp only [Hop.final.injEq] at h; rw [← h]; rfl
    · simp only [Hop.final.injEq] at h; rw [← h]; rfl
    · simp only [Hop.final.injEq] at h; rw [← h]; rfl
  | autoindex d =>
    simp only [hopOf] at h; right
    split at h <;> (simp only [Hop.final.injEq] at h; rw [← h]; rfl)
  | file p s t => simp only [hopOf, Hop.final.injEq] at h; right; rw [← h]; rfl
  | redirect cd l => simp only [hopOf, Hop.final.injEq] at h; left; rw [← h]; rfl
  | text cd t => simp only [hopOf, Hop.final.injEq] at h; left; rw [← h]; rfl
  | close => simp only [hopOf, Hop.final.injEq] at h; left; rw [← h]; rfl
  | proxy up t => simp only [hopOf, Hop.final.injEq] at h; right; rw [← h]; rfl

/-- A file answer of a hop is the hop's file, with the hop's location settings. -/
theorem hopOf_final_file (c : ServeCtx) (np : NPath) (q : Option Bytes) (m : Bytes)
    (e : Option (Nat × List (Bytes × Bytes))) (a : Action) (p : Bytes) (size : Nat) (mtime : Int)
    (eff : Settings) (err : Option (Nat × List (Bytes × Bytes)))
    (h : hopOf c np q m e a = .final (.file p size mtime eff err)) :
    a = .file p size mtime ∧ eff = c.eff np ∧ err = e := by
  cases a with
  | internal n qq => simp [hopOf] at h
  | error code =>
    simp only [hopOf] at h
    split at h
    · split at h
      · simp at h
      · split at h
        · simp at h
        · simp [errorFinal] at h
    · simp [errorFinal] at h
    · simp [errorFinal] at h
  | autoindex d => simp only [hopOf] at h; split at h <;> simp at h
  | file p' s t =>
    simp only [hopOf, Hop.final.injEq, Final.file.injEq] at h
    obtain ⟨h1, h2, h3, h4, h5⟩ := h
    subst h1 h2 h3 h4 h5; exact ⟨rfl, rfl, rfl⟩
  | redirect cd l => simp [hopOf] at h
  | text cd t => simp [hopOf] at h
  | close => simp [hopOf] at h
  | proxy up t => simp [hopOf] at h

theorem final_touches_of_source (P : Bytes → Prop) (f : Final) (a : Action)
    (hs : f.source = none ∨ f.source = some a) (ha : a.Touches P) : f.Touches P := by
  unfold Final.Touches
  rcases hs with hs | hs <;> rw [hs]
  · trivial
  · exact ha

/-- Hop `n`'s routing program is the refusal of its limit or `hop`. -/
theorem hopAt_cases (c : ServeCtx) (np : NPath) (q : Option Bytes) (m : Bytes) (n : Nat) :
    (∃ code, c.hopAt np q m n = .done (.error code)) ∨ c.hopAt np q m n = c.hop np q m := by
  unfold ServeCtx.hopAt
  split
  · rename_i code _; exact .inl ⟨code, rfl⟩
  · exact .inr rfl

theorem hopAt_confined (c : ServeCtx) (np : NPath) (q : Option Bytes) (m : Bytes) (n : Nat)
    (hnp : ∀ s ∈ np.segs, Safe s) :
    (c.hopAt np q m n).Confined (Under (baseOf (c.loc np) (c.eff np))) ∧ (c.hopAt np q m n).RedirectsSafe := by
  rcases hopAt_cases c np q m n with ⟨code, he⟩ | he
  · rw [he]; simp [Step.Confined, Step.RedirectsSafe, Action.RedirectSafe]
  · rw [he]
    exact routeAuth_confined c.h c.sv { c.req with method := m, query := q } (c.vars np q m) np c.users c.authz hnp

theorem source_ne_error (f : Final) (code : Nat) : f.source ≠ some (.error code) := by
  cases f <;> simp [Final.source]

/-- **Confinement over the loop.** Every path the loop `stat`s, serves or lists is in the tree of
the location selected by a path of safe segments. -/
theorem serveLoop_confined (c : ServeCtx) :
    ∀ fuel np q m e, (∀ s ∈ np.segs, Safe s) → (serveLoop c fuel np q m e).Confined c.InTree
  | 0, np, q, m, e, _ => by simp [serveLoop, SStep.Confined, Final.Touches, Final.source]
  | fuel + 1, np, q, m, e, hnp => by
    simp only [serveLoop]
    split
    · simp [SStep.Confined, Final.Touches, Final.source]
    have hmono : ∀ p, Under (baseOf (c.loc np) (c.eff np)) p → c.InTree p :=
      fun p hp => ⟨np, hnp, hp⟩
    obtain ⟨hc, hr⟩ := hopAt_confined c np q m (fuel + 1) hnp
    refine andThen_confined c.InTree _ ?_ (c.hopAt np q m (fuel + 1)) (confined_mono _ _ hmono _ hc) hr
    intro a ha hsafe
    split
    · rename_i f hf
      exact final_touches_of_source _ f a (hopOf_final_source c np q m e a f hf) ha
    · rename_i np' q' m' e' hf
      exact serveLoop_confined c fuel np' q' m' e' (hopOf_again_safe c np q m e a np' q' m' e' hf hsafe)

/-- **Where a final answer's content comes from.** If the loop's answer hands out content (a
file, a listing, a proxied response), that content is the answer of one hop's `routeAuth`
(on some path, method and query, with the request's credentials); a file answer carries that
hop's location settings. -/
theorem serveLoop_source (c : ServeCtx) (o : Bytes → Option Kind) (a : Action) :
    ∀ fuel np q m e (f : Final), (serveLoop c fuel np q m e).run o = f → f.source = some a →
      ∃ np' q' m', (c.hop np' q' m').run o = a ∧
        ∀ p size mtime eff err, f = .file p size mtime eff err → eff = c.eff np'
  | 0, np, q, m, e, f, hf, hs => by
    simp only [serveLoop, SStep.run] at hf; subst hf; simp [Final.source] at hs
  | fuel + 1, np, q, m, e, f, hf, hs => by
    simp only [serveLoop] at hf
    split at hf
    · simp only [SStep.run] at hf; subst hf; simp [Final.source] at hs
    rw [run_andThen] at hf
    generalize hb : (c.hopAt np q m (fuel + 1)).run o = b at hf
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
        refine ⟨np, q, m, hb', ?_⟩
        intro p size mtime eff err hfile
        subst hfile
        exact (hopOf_final_file c np q m e b p size mtime eff err hh).2.1
    · rename_i np' q' m' e' _
      exact serveLoop_source c o a fuel np' q' m' e' f hf hs

end Proofs
end LeanNginx

namespace LeanNginx.Proofs

theorem sconfined_run (P : Bytes → Prop) (o : Bytes → Option Kind) :
    ∀ s : SStep, s.Confined P → (s.run o).Touches P
  | .done f, h => h
  | .stat p k, h => sconfined_run P o (k (o p)) (h.2 (o p))

theorem sconfined_mono (P Q : Bytes → Prop) (hPQ : ∀ p, P p → Q p) :
    ∀ s : SStep, s.Confined P → s.Confined Q
  | .done f, h => by
    simp only [SStep.Confined, Final.Touches] at h ⊢
    split at h
    · rename_i a _
      cases a <;> simp_all [Action.Touches]
    · trivial
  | .stat p k, h => ⟨hPQ p h.1, fun r => sconfined_mono P Q hPQ (k r) (h.2 r)⟩

/-- An invariant of the pending error that every hop keeps, and a property of every final answer
a hop can give while the invariant holds, is a property of the loop's answer. -/
theorem serveLoop_inv (c : ServeCtx) (o : Bytes → Option Kind)
    (I : Option (Nat × List (Bytes × Bytes)) → Prop) (Q : Final → Prop)
    (hcycle : ∀ u, Q (.cycle u))
    (hlimit : ∀ a n, Q (.limit a n))
    (hfin : ∀ np q m e a f, I e → hopOf c np q m e a = .final f → Q f)
    (hagain : ∀ np q m e a np' q' m' e', I e → hopOf c np q m e a = .again np' q' m' e' → I e') :
    ∀ fuel np q m e, I e → Q ((serveLoop c fuel np q m e).run o)
  | 0, np, q, m, e, _ => by simp only [serveLoop, SStep.run]; exact hcycle _
  | fuel + 1, np, q, m, e, hi => by
    simp only [serveLoop]
    split
    · simp only [SStep.run]; exact hlimit _ _
    rw [run_andThen]
    generalize hb : (c.hopAt np q m (fuel + 1)).run o = b
    split
    · rename_i f hf
      exact hfin np q m e b f hi hf
    · rename_i np' q' m' e' hf
      exact serveLoop_inv c o I Q hcycle hlimit hfin hagain fuel np' q' m' e' (hagain np q m e b np' q' m' e' hi hf)

end LeanNginx.Proofs

namespace LeanNginx

def allowField : Bytes × Bytes := (b!"Allow", b!"GET, HEAD")

/-- A 405 answer carries `Allow`: in-memory answers and listings with status 405, and an
`error_page` file answering a 405. -/
def Final.HasAllow : Final → Prop
  | .simple code _ _ ex => code = 405 → allowField ∈ ex
  | .file _ _ _ _ err => ∀ ex, err = some (405, ex) → allowField ∈ ex
  | .listing _ _ code ex => code = 405 → allowField ∈ ex
  | _ => True

namespace Proofs

theorem allow_mem_extra (eff : Settings) (l : List (Bytes × Bytes)) :
    allowField ∈ errorExtraHeaders eff 405 ++ l := by
  simp [errorExtraHeaders, allowField]

theorem allowFor_mem (code : Nat) (l : List (Bytes × Bytes)) (h : code = 405) :
    allowField ∈ allowFor code ++ l := by
  subst h; simp [allowFor, allowField]

theorem hopOf_allow (c : ServeCtx) (np : NPath) (q : Option Bytes) (m : Bytes)
    (e : Option (Nat × List (Bytes × Bytes))) (a : Action) (f : Final)
    (hi : ∀ ex, e = some (405, ex) → allowField ∈ ex) (h : hopOf c np q m e a = .final f) :
    f.HasAllow := by
  cases a with
  | internal n qq => simp [hopOf] at h
  | error code =>
    simp only [hopOf] at h
    split at h
    · split at h
      · simp only [Hop.final.injEq] at h; subst h; simp [Final.HasAllow]
      · split at h
        · simp at h
        · simp only [Hop.final.injEq] at h; subst h
          simp only [Final.HasAllow, errorFinal]
          intro hc; subst hc; exact allow_mem_extra _ _
    · rename_i orig ex _ _
      simp only [Hop.final.injEq] at h; subst h
      simp only [Final.HasAllow, errorFinal]
      intro hc; subst hc; exact hi _ rfl
    · simp only [Hop.final.injEq] at h; subst h
      simp only [Final.HasAllow, errorFinal]
      intro hc; subst hc; exact allow_mem_extra _ _
  | autoindex d =>
    simp only [hopOf] at h
    split at h
    · simp only [Hop.final.injEq] at h; subst h; simp [Final.HasAllow]
    · simp only [Hop.final.injEq] at h; subst h
      simp only [Final.HasAllow]
      intro hc; subst hc; first | exact hi _ rfl | (rename_i he; exact hi _ he)
  | file p s t =>
    simp only [hopOf, Hop.final.injEq] at h; subst h
    simp only [Final.HasAllow]; exact hi
  | redirect cd l =>
    simp only [hopOf, Hop.final.injEq] at h; subst h
    simp only [Final.HasAllow]
    intro hc; exact List.mem_cons_of_mem _ (allowFor_mem _ _ hc)
  | text cd t =>
    simp only [hopOf, Hop.final.injEq] at h; subst h
    simp only [Final.HasAllow]
    intro hc; exact allowFor_mem _ _ hc
  | close => simp only [hopOf, Hop.final.injEq] at h; subst h; trivial
  | proxy up t => simp only [hopOf, Hop.final.injEq] at h; subst h; trivial

theorem hopOf_again_allow (c : ServeCtx) (np : NPath) (q : Option Bytes) (m : Bytes)
    (e : Option (Nat × List (Bytes × Bytes))) (a : Action) (np' : NPath) (q' : Option Bytes)
    (m' : Bytes) (e' : Option (Nat × List (Bytes × Bytes)))
    (hi : ∀ ex, e = some (405, ex) → allowField ∈ ex) (h : hopOf c np q m e a = .again np' q' m' e') :
    ∀ ex, e' = some (405, ex) → allowField ∈ ex := by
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
          intro ex hex
          simp only [Option.some.injEq, Prod.mk.injEq] at hex
          obtain ⟨hc, hx⟩ := hex; subst hc hx
          simp [errorExtraHeaders, allowField]
        · simp at h
    · simp at h
    · simp at h
  | autoindex d => simp only [hopOf] at h; split at h <;> simp at h
  | file p s t => simp [hopOf] at h
  | redirect cd l => simp [hopOf] at h
  | text cd t => simp [hopOf] at h
  | close => simp [hopOf] at h
  | proxy up t => simp [hopOf] at h

/-- The pending error's extra headers are `errorExtraHeaders` of some hop's location. -/
def ErrFrom (c : ServeCtx) (e : Option (Nat × List (Bytes × Bytes))) : Prop :=
  ∀ code ex, e = some (code, ex) → ∃ np, ex = errorExtraHeaders (c.eff np) code

theorem hopOf_again_errFrom (c : ServeCtx) (np : NPath) (q : Option Bytes) (m : Bytes)
    (e : Option (Nat × List (Bytes × Bytes))) (a : Action) (np' : NPath) (q' : Option Bytes)
    (m' : Bytes) (e' : Option (Nat × List (Bytes × Bytes)))
    (hi : ErrFrom c e) (h : hopOf c np q m e a = .again np' q' m' e') : ErrFrom c e' := by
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
          exact ⟨np, rfl⟩
        · simp at h
    · simp at h
    · simp at h
  | autoindex d => simp only [hopOf] at h; split at h <;> simp at h
  | file p s t => simp [hopOf] at h
  | redirect cd l => simp [hopOf] at h
  | text cd t => simp [hopOf] at h
  | close => simp [hopOf] at h
  | proxy up t => simp [hopOf] at h

theorem hopOf_file_errFrom (c : ServeCtx) (np : NPath) (q : Option Bytes) (m : Bytes)
    (e : Option (Nat × List (Bytes × Bytes))) (a : Action) (f : Final)
    (hi : ErrFrom c e) (h : hopOf c np q m e a = .final f) :
    ∀ p size mtime eff code ex, f = .file p size mtime eff (some (code, ex)) →
      ∃ np, ex = errorExtraHeaders (c.eff np) code := by
  intro p size mtime eff code ex hf
  subst hf
  obtain ⟨-, -, he⟩ := hopOf_final_file c np q m e a p size mtime eff _ h
  exact hi code ex he.symm

end Proofs

/-! ## Models of the shell's loops

`Main.connLoop`, `Main.readChunked` and `Main.relayLoop` are I/O loops around `connStep`,
`chunkNext` and `RelaySt.feed`. These functions run the same steps over bytes that have all
arrived (a buffer, or a list of pieces as reads return them), so that the specs can say what the
loops compute. -/

/-- The bytes of one request as the connection loop takes it from the stream: empty-line bytes
(CR/LF, ignored before a request), the head (which parses to `r`), the empty line that ends it
(LF LF or LF CR LF), and its body: exactly `Content-Length` bytes, which are the body handed to the
answer; or, for a chunked request, a well-formed chunked encoding, whose data is the body. -/
def RequestWire (r : Request) (body w : Bytes) : Prop :=
  ∃ pre head sep, (∀ c ∈ pre, c = 10 ∨ c = 13) ∧ (sep = [10, 10] ∨ sep = [10, 13, 10]) ∧
    parseRequest head = .ok r ∧
    ((r.chunked = false ∧ body.length = r.contentLength ∧ w = pre ++ head ++ sep ++ body) ∨
     (r.chunked = true ∧ ∃ cs zs x tr, chunkedOk cs zs x tr = true ∧ body = cs.flatMap Chunk.data ∧
        w = pre ++ head ++ sep ++ chunkedWire cs zs x tr))

/-- `l` is the wires of the requests `rs`, in order, back to back, followed by `left`. -/
def PipelineWire : List (Request × Bytes) → Bytes → Bytes → Prop
  | [], l, left => l = left
  | rb :: rs, l, left => ∃ w rest, l = w ++ rest ∧ RequestWire rb.1 rb.2 w ∧ PipelineWire rs rest left

/-- One request taken from a buffer that holds everything the client sent so far, as the
connection loop takes it (`connStep` from position 0; a chunked body read by `chunkNext` from the
bytes after the head): the request, its body, and where the next request starts. -/
def connTake (mb : Nat) (buf : ByteArray) : Option (Request × Bytes × ByteArray) :=
  match connStep buf 0 mb with
  | .serve req _ body rest => some (req, body.data.toList, rest)
  | .chunked req _ piece =>
    match chunkNext mb .start 0 piece with
    | (.done rest, out) => some (req, out, rest)
    | _ => none
  | _ => none

/-- Up to `n` pipelined requests, in the order the connection loop answers them (each answer
keeping the connection open), and the bytes left after them. -/
def pipeline (mb : Nat) : Nat → ByteArray → List (Request × Bytes) × ByteArray
  | 0, buf => ([], buf)
  | n + 1, buf =>
    match connTake mb buf with
    | some (r, b, rest) => ((r, b) :: (pipeline mb n rest).1, (pipeline mb n rest).2)
    | none => ([], buf)

/-- `Main.readChunked` over the pieces it reads (the first: the bytes after the head): the
decoded body and the rest of the last piece, where the next request starts; `none` when it is
refused or the pieces run out first. -/
def chunkLoop (limit : Nat) : ChunkSt → Nat → List ByteArray → Option (Bytes × ByteArray)
  | _, _, [] => none
  | st, total, p :: ps =>
    match chunkNext limit st total p with
    | (.done rest, out) => some (out, rest)
    | (.more st' t', out) => (chunkLoop limit st' t' ps).map fun r => (out ++ r.1, r.2)
    | (.refuse _, _) => none

/-- `Main.relayLoop` over the pieces read from the upstream: the final state and every byte sent
to the client. -/
def RelaySt.run : RelaySt → List ByteArray → RelaySt × Bytes
  | st, [] => (st, [])
  | st, d :: ds =>
    if st.waiting then
      ((st.feed d).1.run ds |>.1, (st.feed d).2.bytes d ++ ((st.feed d).1.run ds).2)
    else (st, [])

end LeanNginx
