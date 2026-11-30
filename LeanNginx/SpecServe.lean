import LeanNginx.Spec
import LeanNginx.Serve
import LeanNginx.Proxy
import LeanNginx.Proofs.Loop
/-!
# Specification of the serve loop, request framing and the proxy wire format

The decisions `Main.lean` used to make itself (internal redirects and `error_page`, where a
request ends, keep-alive, the proxy's request and response heads, log lines), stated for all
inputs. Same rules as `Spec.lean`: every theorem has a docstring, vectors are kernel-checked, and
`./audit.sh` checks the axioms.
-/

set_option linter.unusedSimpArgs false

namespace LeanNginx.Spec
open LeanNginx LeanNginx.Proofs

/-! ## 1. Internal redirects and `error_page` over the whole loop (nginx-tests: `error_page.t`) -/

/-- **R14 over the loop: a served file was authorized.** Whatever internal redirects and
`error_page` hops the request went through, and whatever the file system answers: if the final
answer is a file, it is the file that some path `np'` names in the location `np'` selects, that
location's `auth_basic` check passed for the request's own credentials, and the file is answered
with that location's settings. -/
theorem serveLoop_file_authorized (c : Ctx) (o : Bytes → Option Kind) (fuel : Nat) (np : NPath)
    (q : Option Bytes) (m : Bytes) (e : Option (Nat × List (Bytes × Bytes))) (p : Bytes)
    (size : Nat) (mtime : Int) (eff : Settings) (err : Option (Nat × List (Bytes × Bytes)))
    (hr : (serveLoop c fuel np q m e).run o = .file p size mtime eff err) :
    ∃ np', FileOf (c.loc np') (c.eff np') np' p ∧ authDenied (c.eff np') c.users c.authz = false ∧
      eff = c.eff np' := by
  obtain ⟨np₁, q₁, m₁, hhop, heff⟩ :=
    serveLoop_source c o (.file p size mtime) fuel np q m e _ hr rfl
  obtain ⟨np', hsel, hfile, hauth⟩ :=
    routeAuth_file_authorized c.h c.sv _ _ np₁ c.users c.authz o p size mtime hhop
  have hl : c.loc np' = c.loc np₁ := hsel
  have he : c.eff np' = c.eff np₁ := by simp only [Ctx.eff, hl]
  refine ⟨np', ?_, ?_, ?_⟩
  · rw [hl, he]; exact hfile
  · rw [he]; exact hauth
  · rw [he]; exact heff _ _ _ _ _ rfl

/-- **R15 over the loop: no content without access.** If the final answer hands out content (a
file, a directory listing, a proxied response), it is the answer of one hop's `routeAuth`, and
the `auth_basic` check of the location that hop selected passed for the request's credentials. -/
theorem serveLoop_content_authorized (c : Ctx) (o : Bytes → Option Kind) (fuel : Nat)
    (np : NPath) (q : Option Bytes) (m : Bytes) (e : Option (Nat × List (Bytes × Bytes)))
    (a : Action) (hs : ((serveLoop c fuel np q m e).run o).source = some a) :
    a.isContent = true ∧ ∃ np' q' m', (c.hop np' q' m').run o = a ∧
      authDenied (c.eff np') c.users c.authz = false := by
  obtain ⟨np₁, q₁, m₁, hhop, -⟩ := serveLoop_source c o a fuel np q m e _ rfl hs
  have hc : a.isContent = true := by
    revert hs; cases (serveLoop c fuel np q m e).run o <;> simp [Final.source] <;>
      (intro h; subst h; rfl)
  refine ⟨hc, np₁, q₁, m₁, hhop, ?_⟩
  exact routeAuth_content_authorized c.h c.sv { c.req with method := m₁, query := q₁ }
    (c.vars np₁ q₁ m₁) np₁ c.users c.authz o (by unfold Ctx.hop at hhop; rw [hhop]; exact hc)

/-- **R7 over the loop: confinement.** Starting from a path of safe segments, every path the loop
`stat`s, serves or lists, on every hop, is below the directory (`alias`, else `root`) of the
location selected by a path of safe segments. -/
theorem serveLoop_confined (c : Ctx) (fuel : Nat) (np : NPath) (q : Option Bytes) (m : Bytes)
    (e : Option (Nat × List (Bytes × Bytes))) (hnp : ∀ s ∈ np.segs, Safe s) :
    (serveLoop c fuel np q m e).Confined c.InTree :=
  Proofs.serveLoop_confined c fuel np q m e hnp

/-- **The hop bound.** With no hops left the loop answers `.cycle` (the shell then sends
`cycleFinal`, a 500, and logs `cycleLogLine`), without asking the file system anything; a request
gets `maxHops` = 10 hops, as in nginx. -/
theorem serveLoop_exhausted (c : Ctx) (np : NPath) (q : Option Bytes) (m : Bytes)
    (e : Option (Nat × List (Bytes × Bytes))) :
    serveLoop c 0 np q m e = .done (.cycle np.uri) ∧ maxHops = 10 ∧
      ∃ body, cycleFinal c.h = .simple 500 b!"text/html" body [] :=
  ⟨rfl, rfl, _, rfl⟩

/-- The `serveRequest` program on a server and a normalised path is the loop with `maxHops` hops
and the request's own method, query and `Authorization`. -/
theorem serveRequest_loop (h : HttpConf) (port : Nat) (req : Request) (vars : Server → Vars)
    (users : Bytes → List (Bytes × Bytes)) (sv : Server) (np : NPath)
    (hsv : selectServer h.servers port req.host = some sv) (hnp : normalizePath req.path = some np) :
    serveRequest h port req vars users =
      serveLoop { h, sv, req, v0 := vars sv, port, users, authz := header? req.headers b!"authorization" }
        maxHops np req.query req.method none := by
  simp [serveRequest, hsv, hnp]

/-- **End to end, R14: the file a request is finally answered with was authorized.** For every
configuration, request, credential and file-system state: if `serveRequest` answers with a file,
the request's server was selected, the file is the file of a path `np'` in the location `np'`
selects, and that location's `auth_basic` check passed for the request's `Authorization`. -/
theorem serveRequest_file_authorized (h : HttpConf) (port : Nat) (req : Request)
    (vars : Server → Vars) (users : Bytes → List (Bytes × Bytes)) (o : Bytes → Option Kind)
    (p : Bytes) (size : Nat) (mtime : Int) (eff : Settings) (err : Option (Nat × List (Bytes × Bytes)))
    (hr : (serveRequest h port req vars users).run o = .file p size mtime eff err) :
    ∃ sv np', selectServer h.servers port req.host = some sv ∧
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
    · obtain ⟨np', h1, h2, h3⟩ := serveLoop_file_authorized _ o _ _ _ _ _ p size mtime eff err hr
      exact ⟨sv, np', hsv, h1, h2, h3⟩

/-- **End to end, R15: no content without access.** If `serveRequest` hands out content, it is
the answer `routeAuth` gave on some hop of the request's server, and that hop's location let the
request's `Authorization` through. -/
theorem serveRequest_content_authorized (h : HttpConf) (port : Nat) (req : Request)
    (vars : Server → Vars) (users : Bytes → List (Bytes × Bytes)) (o : Bytes → Option Kind)
    (a : Action) (hs : ((serveRequest h port req vars users).run o).source = some a) :
    a.isContent = true ∧ ∃ sv np' req' v', selectServer h.servers port req.host = some sv ∧
      (routeAuth h sv req' v' np' users (header? req.headers b!"authorization")).run o = a ∧
      authDenied (effective h sv ((selectLocation sv.locations np'.uri).getD defaultLocation))
        users (header? req.headers b!"authorization") = false := by
  unfold serveRequest at hs
  split at hs
  · simp [SStep.run, errorFinal, Final.source] at hs
  · rename_i sv hsv
    split at hs
    · simp [SStep.run, errorFinal, Final.source] at hs
    · obtain ⟨hc, np', q', m', hhop, hauth⟩ := serveLoop_content_authorized _ o _ _ _ _ _ a hs
      exact ⟨hc, sv, np', _, _, hsv, hhop, hauth⟩

/-- **End to end, R7: no path traversal over internal redirects.** For every configuration,
request and file system: every path `serveRequest` `stat`s, serves or lists, on every hop, is
below the directory of the location selected by a path of safe segments. -/
theorem serveRequest_confined (h : HttpConf) (port : Nat) (req : Request) (vars : Server → Vars)
    (users : Bytes → List (Bytes × Bytes)) :
    (serveRequest h port req vars users).Confined fun p =>
      ∃ sv, ∃ np : NPath, selectServer h.servers port req.host = some sv ∧ (∀ s ∈ np.segs, Safe s) ∧
        (let l := (selectLocation sv.locations np.uri).getD defaultLocation
         Under (baseOf l (effective h sv l)) p) := by
  unfold serveRequest
  split
  · simp [SStep.Confined, Final.Touches, errorFinal, Final.source]
  · rename_i sv hsv
    split
    · simp [SStep.Confined, Final.Touches, errorFinal, Final.source]
    · rename_i np hnp
      have hc := Proofs.serveLoop_confined
        { h, sv, req, v0 := vars sv, port, users, authz := header? req.headers b!"authorization" }
        maxHops np req.query req.method none (normalizePath_safe _ np hnp)
      exact sconfined_mono _ _ (fun p ⟨np', hs, hu⟩ => ⟨sv, np', hsv, hs, hu⟩) _ hc

/-- **Every 405 carries `Allow`, also through `error_page`** (RFC 9110 §15.5.6). Whatever the
configuration, request and file system: if the loop answers with status 405 (an error page, a
`return 405 …`, or an `error_page` file or listing answering a 405), the answer's extra headers
contain `Allow: GET, HEAD`. -/
theorem serveRequest_405_allow (h : HttpConf) (port : Nat) (req : Request) (vars : Server → Vars)
    (users : Bytes → List (Bytes × Bytes)) (o : Bytes → Option Kind) :
    ((serveRequest h port req vars users).run o).HasAllow := by
  unfold serveRequest
  split
  · simp [SStep.run, errorFinal, Final.HasAllow]
  · split
    · simp [SStep.run, errorFinal, Final.HasAllow]
    · exact serveLoop_inv _ o (fun e => ∀ ex, e = some (405, ex) → allowField ∈ ex) Final.HasAllow
        (fun _ => trivial)
        (fun np q m e a f hi hf => hopOf_allow _ np q m e a f hi hf)
        (fun np q m e a np' q' m' e' hi hf => hopOf_again_allow _ np q m e a np' q' m' e' hi hf)
        _ _ _ _ _ (by simp)

/-- **An `error_page` answer keeps the error's own headers.** If the loop answers with an
`error_page` file for error `code`, the file is sent with `errorExtraHeaders` of the location that
raised the error: `WWW-Authenticate` for a 401 from `auth_basic`, `Allow` for a 405 (nginx keeps
both). -/
theorem serveRequest_errorPage_headers (h : HttpConf) (port : Nat) (req : Request)
    (vars : Server → Vars) (users : Bytes → List (Bytes × Bytes)) (o : Bytes → Option Kind)
    (p : Bytes) (size : Nat) (mtime : Int) (eff : Settings) (code : Nat) (ex : List (Bytes × Bytes))
    (hr : (serveRequest h port req vars users).run o = .file p size mtime eff (some (code, ex))) :
    ∃ sv, ∃ np : NPath, selectServer h.servers port req.host = some sv ∧
      ex = errorExtraHeaders
        (effective h sv ((selectLocation sv.locations np.uri).getD defaultLocation)) code := by
  unfold serveRequest at hr
  split at hr
  · simp [SStep.run, errorFinal] at hr
  · rename_i sv hsv
    split at hr
    · simp [SStep.run, errorFinal] at hr
    · rename_i np₀ _
      have := serveLoop_inv _ o (ErrFrom _)
        (fun f => ∀ p size mtime eff code ex, f = .file p size mtime eff (some (code, ex)) →
          ∃ np, ex = errorExtraHeaders (Ctx.eff ⟨h, sv, req, vars sv, port, users,
            header? req.headers b!"authorization"⟩ np) code)
        (fun _ => by simp)
        (fun np q m e a f hi hf => hopOf_file_errFrom _ np q m e a f hi hf)
        (fun np q m e a np' q' m' e' hi hf => hopOf_again_errFrom _ np q m e a np' q' m' e' hi hf)
        maxHops np₀ req.query req.method none (fun _ _ h => nomatch h)
      obtain ⟨np, hnp⟩ := this p size mtime eff code ex hr
      exact ⟨sv, np, hsv, hnp⟩

/-- `errorExtraHeaders` of a 401 is the location's `WWW-Authenticate` challenge; so an
`error_page 401` file answer carries the challenge (`serveRequest_errorPage_headers`). -/
theorem errorExtraHeaders_401 (eff : Settings) : errorExtraHeaders eff 401 = authChallenge eff := by
  simp [errorExtraHeaders]

/-! ## 2. File answers (nginx-tests: `http_error_page.t`, `gzip.t`) -/

/-- **An `error_page` file is sent with the error's status and headers.** Its head has the error's
code, `Content-Type`, `Content-Length` equal to the file's size, then the error's extra headers;
the whole file follows unless the request was HEAD. -/
theorem filePlan_error (types : List (Bytes × Bytes)) (req : Request) (path : Bytes) (size : Nat)
    (mtime : Int) (eff : Settings) (code : Nat) (ex : List (Bytes × Bytes)) :
    ∃ mime, filePlan types req path size mtime eff (some (code, ex)) =
      .plain code ([(b!"Content-Type", mime), (b!"Content-Length", decDigits size)] ++ ex)
        (if req.method == b!"HEAD" then none else some (0, size)) :=
  ⟨_, rfl⟩

/-- **A plain file answer is `fileResponse` plus `add_header`.** When the file is not compressed,
the plan's status and byte range are `fileResponse`'s (so R19/R20 apply: `Content-Length` is the
range's length and the range lies in the file), its headers are `fileResponse`'s followed by the
`add_header` fields for that status, and HEAD gets no body. -/
theorem filePlan_plain (types : List (Bytes × Bytes)) (req : Request) (path : Bytes) (size : Nat)
    (mtime : Int) (eff : Settings) (st : Nat) (hs : List (Bytes × Bytes)) (body : Option (Nat × Nat))
    (h : filePlan types req path size mtime eff none = .plain st hs body) :
    ∃ mime, let fr := fileResponse req mime size mtime
      st = fr.status ∧ hs = fr.headers ++ addFor (eff.addHeaders.getD []) fr.status ∧
      body = (if req.method == b!"HEAD" then none else fr.body) := by
  simp only [filePlan] at h
  split at h
  · simp at h
  · simp only [FilePlan.plain.injEq] at h
    exact ⟨_, h.1.symm, h.2.1.symm, h.2.2.symm⟩

/-- **gzip only where it may be, with honest headers.** A gzip plan is chosen only for a 200
`fileResponse` (no range, no 304) where `gzipApplies` holds, and its headers for `z` compressed
bytes are `gzipHeaders … z` followed by the 200 `add_header` fields. -/
theorem filePlan_gzip (types : List (Bytes × Bytes)) (req : Request) (path : Bytes) (size : Nat)
    (mtime : Int) (eff : Settings) (err : Option (Nat × List (Bytes × Bytes))) (level : Nat)
    (hdrs : Nat → List (Bytes × Bytes))
    (h : filePlan types req path size mtime eff err = .gzip level hdrs) :
    err = none ∧ ∃ mime, (fileResponse req mime size mtime).status = 200 ∧
      gzipApplies eff req mime size = true ∧
      ∀ z, hdrs z = gzipHeaders mime size mtime z (eff.gzipVary.getD false) ++
        addFor (eff.addHeaders.getD []) 200 := by
  simp only [filePlan] at h
  split at h
  · simp at h
  · split at h
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      simp only [FilePlan.gzip.injEq] at h
      refine ⟨rfl, _, hc.1, hc.2, fun z => ?_⟩
      rw [← h.2]
    · simp at h

/-- **gzip headers** (RFC 9110 §8.4, §8.6, §8.8.3, §12.5.5): `Content-Encoding: gzip`, a
`Content-Length` equal to the compressed size (exactly one), a weak `ETag`, and
`Vary: Accept-Encoding` exactly when `gzip_vary` is on. -/
theorem gzipHeaders_spec (mime : Bytes) (size : Nat) (mtime : Int) (z : Nat) (vary : Bool) :
    let hs := gzipHeaders mime size mtime z vary
    (b!"Content-Encoding", b!"gzip") ∈ hs ∧
    headerVals hs b!"Content-Length" = [decDigits z] ∧
    (b!"ETag", weakEtag (etag size mtime)) ∈ hs ∧ isPrefixB b!"W/" (weakEtag (etag size mtime)) = true ∧
    ((b!"Vary", b!"Accept-Encoding") ∈ hs ↔ vary = true) := by
  refine ⟨by simp [gzipHeaders], ?_, by simp [gzipHeaders], ?_, ?_⟩
  · cases vary <;> simp [gzipHeaders, headerVals] <;> decide
  · unfold weakEtag
    split
    · assumption
    · simp [isPrefixB, List.isPrefixOf]
  · cases vary <;> simp [gzipHeaders]

end LeanNginx.Spec
