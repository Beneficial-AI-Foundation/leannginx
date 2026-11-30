import LeanNginx.Spec
import LeanNginx.Serve
import LeanNginx.Proxy
import LeanNginx.Proofs.Loop
import LeanNginx.Proofs.Frame
import LeanNginx.Proofs.Proxy
import LeanNginx.Proofs.Wire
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
theorem serveLoop_file_authorized (c : ServeCtx) (o : Bytes → Option Kind) (fuel : Nat) (np : NPath)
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
  have he : c.eff np' = c.eff np₁ := by simp only [ServeCtx.eff, hl]
  refine ⟨np', ?_, ?_, ?_⟩
  · rw [hl, he]; exact hfile
  · rw [he]; exact hauth
  · rw [he]; exact heff _ _ _ _ _ rfl

/-- **R15 over the loop: no content without access.** If the final answer hands out content (a
file, a directory listing, a proxied response), it is the answer of one hop's `routeAuth`, and
the `auth_basic` check of the location that hop selected passed for the request's credentials. -/
theorem serveLoop_content_authorized (c : ServeCtx) (o : Bytes → Option Kind) (fuel : Nat)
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
    (c.vars np₁ q₁ m₁) np₁ c.users c.authz o (by unfold ServeCtx.hop at hhop; rw [hhop]; exact hc)

/-- **R7 over the loop: confinement.** Starting from a path of safe segments, every path the loop
`stat`s, serves or lists, on every hop, is below the directory (`alias`, else `root`) of the
location selected by a path of safe segments. -/
theorem serveLoop_confined (c : ServeCtx) (fuel : Nat) (np : NPath) (q : Option Bytes) (m : Bytes)
    (e : Option (Nat × List (Bytes × Bytes))) (hnp : ∀ s ∈ np.segs, Safe s) :
    (serveLoop c fuel np q m e).Confined c.InTree :=
  Proofs.serveLoop_confined c fuel np q m e hnp

/-- **The hop bound.** With no hops left the loop answers `.cycle` (the shell then sends
`cycleFinal`, a 500, and logs `cycleLogLine`), without asking the file system anything; a request
gets `maxHops` = 10 hops, as in nginx. -/
theorem serveLoop_exhausted (c : ServeCtx) (np : NPath) (q : Option Bytes) (m : Bytes)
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
          ∃ np, ex = errorExtraHeaders (ServeCtx.eff ⟨h, sv, req, vars sv, port, users,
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


/-- A server for the loop vectors: `/s/` needs a password and has `error_page 401 /e.html`;
`/p/` has `error_page 405 /e.html`; `= /e.html` is public; `/c/` falls back to `$uri` itself
(`try_files /nope $uri`, an internal-redirect cycle). -/
def tLoopServer : Server :=
  { listens := [⟨none, 80, false, false⟩], s := { root := some b!"/w" },
    locations := [
      { kind := .pre, uri := b!"/s/",
        s := { authBasic := some (some b!"r"), errorPages := some [(401, b!"/e.html")] } },
      { kind := .pre, uri := b!"/p/", s := { errorPages := some [(405, b!"/e.html")] } },
      { kind := .exact, uri := b!"/e.html" },
      { kind := .pre, uri := b!"/c/", tryFiles := some [b!"/nope", b!"$uri"] }] }

def tLoopHttp : HttpConf := { servers := [tLoopServer] }

def tLoopFs (p : Bytes) : Option Kind := if p == b!"/w/e.html" then some (.file 3 0) else none

def tLoop (m path : Bytes) : Final :=
  (serveRequest tLoopHttp 80 (tReq m path) (fun _ => tVars) (fun _ => [])).run tLoopFs

/-- Loop vectors: a 401 answered by its `error_page` file keeps the `WWW-Authenticate`
challenge; a 405 answered by its `error_page` file (as GET) keeps `Allow`; a `try_files`
fallback to itself ends in `.cycle` after `maxHops` hops. -/
theorem vector_serve_loop :
    (match tLoop b!"GET" b!"/s/x" with
      | .file p _ _ _ (some (c, ex)) => (p, c, ex) | _ => ([], 0, [])) =
      (b!"/w/e.html", 401, [(b!"WWW-Authenticate", b!"Basic realm=\"r\"")]) ∧
    (match tLoop b!"POST" b!"/p/x" with
      | .file p _ _ _ (some (c, ex)) => (p, c, ex) | _ => ([], 0, [])) =
      (b!"/w/e.html", 405, [(b!"Allow", b!"GET, HEAD")]) ∧
    (match tLoop b!"GET" b!"/c/x" with | .cycle u => u | _ => []) = b!"/c/x" := by
  decide +kernel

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
`fileResponse` (no range, no 304) where `gzipApplies` holds, its headers for `z` compressed
bytes are `gzipHeaders … z` followed by the 200 `add_header` fields, and the compressed bytes are
sent unless the request is HEAD. -/
theorem filePlan_gzip (types : List (Bytes × Bytes)) (req : Request) (path : Bytes) (size : Nat)
    (mtime : Int) (eff : Settings) (err : Option (Nat × List (Bytes × Bytes))) (level : Nat)
    (hdrs : Nat → List (Bytes × Bytes)) (sendBody : Bool)
    (h : filePlan types req path size mtime eff err = .gzip level hdrs sendBody) :
    err = none ∧ sendBody = !(req.method == b!"HEAD") ∧ ∃ mime, (fileResponse req mime size mtime).status = 200 ∧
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
      refine ⟨rfl, h.2.2.symm, _, hc.1, hc.2, fun z => ?_⟩
      rw [← h.2.1]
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

/-! ## 3. Request framing — RFC 9112 §2.2, §6 (nginx-tests: `http_keepalive.t`, `body.t`) -/

/-- **A framed request is exactly what the buffer holds, in order: no desync.** When `frame`
says a request is ready, the buffer is: ignored empty-line bytes (CR/LF only, RFC 9112 §2.2),
the head, the empty line that ends it (LF LF or LF CR LF), a body of exactly `Content-Length`
bytes, and the rest, which is where the next request starts. The head parses to the request
(`parseRequest`, R1), the body is within the limit, and it lies inside the buffer. So the server
reads the next request exactly where a front proxy using the same `Content-Length` would. -/
theorem frame_ready (buf : ByteArray) (k mb : Nat) (req : Request) (hs he bs be : Nat)
    (h : frame buf k mb = .ready req hs he bs be) :
    let l := buf.data.toList
    l = l.take hs ++ l.extract hs he ++ l.extract he bs ++ l.extract bs be ++ l.drop be ∧
    (∀ c ∈ l.take hs, c = 10 ∨ c = 13) ∧
    (l.extract he bs = [10, 10] ∨ l.extract he bs = [10, 13, 10]) ∧
    parseRequest (l.extract hs he) = .ok req ∧
    (l.extract bs be).length = req.contentLength ∧ req.contentLength ≤ mb ∧ be ≤ buf.size ∧
    ∀ j, max hs k ≤ j → j < he → headEndAt buf j = none := by
  intro l
  unfold frame at h; dsimp only at h
  split at h
  · split at h <;> simp at h
  · rename_i he' bs' hfind
    obtain ⟨h1, h2, h3, h4⟩ := findHeadEndFrom_first buf _ _ rfl he' bs' hfind
    have hb := headEndAt_bound buf he' bs' h3
    have hsk := skipNL_spec buf 0
    split at h
    · simp at h
    · split at h
      · simp at h
      · rename_i req' hp
        split at h
        · simp at h
        · split at h
          · simp at h
          · rename_i hcl hsz
            simp only [Frame.ready.injEq] at h
            obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
            have hsize : buf.size = l.length := size_eq buf
            have hs1 : skipNL buf 0 ≤ he' := by omega
            refine ⟨list_split5 l _ _ _ _ hs1 (Nat.le_of_lt hb.1) (Nat.le_add_right _ _),
              take_all_nl buf _ (fun j hj => hsk.2.2 j (Nat.zero_le _) hj), headEndAt_sep buf _ _ h3,
              ?_, ?_, by omega, by omega, h4⟩
            · rw [← hp, ByteArray.data_extract, Array.toList_extract]
            · rw [List.extract_eq_take_drop, List.length_take, List.length_drop]; omega

/-- **Every other verdict reads nothing and keeps nothing.** A head that is too large (431), does
not parse (its status), or announces a body over the limit (413) is answered and the connection
is closed: the shell sends `rejectCode` with `Connection: close` (`sendErrorPage`), and
`keepAfter` could not keep it open for those statuses either (they are in `closesStream`, except
`parseRequest`'s 411, which the shell closes on unconditionally). -/
theorem frame_reject (buf : ByteArray) (k mb : Nat) (code : Nat)
    (h : (frame buf k mb).rejectCode = some code) :
    code = 431 ∨ code = 413 ∨ ∃ hs he, frame buf k mb = .bad code hs he ∧
      parseRequest (buf.data.toList.extract hs he) = .error code := by
  revert h
  unfold frame; dsimp only
  split
  · split <;> simp [Frame.rejectCode] <;> omega
  · rename_i he' bs' _
    split
    · simp [Frame.rejectCode]; omega
    · split
      · rename_i code' hp
        simp only [Frame.rejectCode, Option.some.injEq]
        intro hc; subst hc
        refine Or.inr (Or.inr ⟨_, _, rfl, ?_⟩)
        rw [← hp, ByteArray.data_extract, Array.toList_extract]
      · split
        · simp [Frame.rejectCode]; omega
        · split <;> simp [Frame.rejectCode]

/-- **Incremental scanning finds the same request.** The shell keeps the `scanned` position of a
`needHead` verdict and, after the next read, scans only from there (no quadratic rescan). As long
as no head ends before that position, framing from it gives exactly the verdict of framing the
whole buffer from the start. -/
theorem frame_incremental (buf : ByteArray) (k mb : Nat) (hk : Proofs.NoEndBefore buf k) :
    frame buf k mb = frame buf 0 mb := by
  unfold frame; dsimp only
  have : findHeadEndFrom buf (max (skipNL buf 0) k) = findHeadEndFrom buf (max (skipNL buf 0) 0) := by
    rw [Nat.max_zero]
    by_cases hle : k ≤ skipNL buf 0
    · rw [Nat.max_eq_left hle]
    · rw [Nat.max_eq_right (by omega)]
      exact (findHeadEndFrom_skip buf _ _ _ rfl (by omega)
        (fun x hx1 hx2 => hk x hx1 hx2)).symm
  rw [this]

/-- **The invariant behind incremental scanning holds after every read.** If no head ends before
`k` in the buffer and framing it says `needHead k'`, then after appending any bytes no head ends
before `k'` either (only the last two bytes can start an empty line that the new bytes
complete). The shell starts every request with `k = 0`, where the invariant is trivial. -/
theorem frame_needHead_append (buf d : ByteArray) (k mb k' : Nat) (hk : Proofs.NoEndBefore buf k)
    (h : frame buf k mb = .needHead k') : Proofs.NoEndBefore (buf ++ d) k' := by
  rw [frame_incremental buf k mb hk] at h
  unfold frame at h; dsimp only at h
  split at h
  · rename_i hnone
    split at h
    · simp at h
    · simp only [Frame.needHead.injEq] at h
      subst h
      intro j hj1 hj2
      have hsk := skipNL_spec buf 0
      have hmono := skipNL_append buf d 0 (Nat.zero_le _)
      have hall := findHeadEndFrom_none buf _ _ rfl hnone
      rw [Nat.max_zero] at hall
      have hj : j + 2 < buf.size := by omega
      rw [headEndAt_append buf d j hj]
      exact hall j (by omega) (by omega)
  · split at h
    · simp at h
    · split at h
      · simp at h
      · split at h
        · simp at h
        · split at h <;> simp at h

/-- The shell starts framing every request at position 0, where the incremental-scan invariant
holds trivially. -/
theorem noEndBefore_zero (buf : ByteArray) : Proofs.NoEndBefore buf 0 :=
  fun _ _ h => absurd h (Nat.not_lt_zero _)

/-- **Keep-alive is decided in one place, and the `Connection` header says it.** The connection
stays open only if `keepalive_timeout` is not 0, the client asked for keep-alive (RFC 9112 §9.3),
the status leaves the stream in order and the response was completely framed; with
`keepalive_timeout 0` every response says `Connection: close`. The shell sends
`connHeader (keepAfter …)` and loops exactly when the same value is true. -/
theorem keepAfter_spec (ka : Nat) (req : Request) (code : Nat) (complete : Bool) :
    (keepAfter ka req code complete = true ↔
      ka ≠ 0 ∧ req.keepAlive = true ∧ code ∉ closesStream ∧ complete = true) ∧
    (ka = 0 → connHeader (keepAfter ka req code complete) = (b!"Connection", b!"close")) ∧
    (connHeader true = (b!"Connection", b!"keep-alive")) ∧
    (connHeader false = (b!"Connection", b!"close")) := by
  refine ⟨?_, fun h0 => by simp [keepAfter, h0, connHeader], rfl, rfl⟩
  simp [keepAfter, Bool.and_eq_true, and_assoc]

/-- **The body limit.** `client_max_body_size n` (n > 0) limits bodies to `n` bytes, the default
is 1 MiB, and `0` (no limit in nginx) is `maxBodyBuffered` = 64 MiB here, because bodies are held
in memory. A ready request's body is within the limit (`frame_ready`). -/
theorem bodyLimit_spec (h : HttpConf) :
    bodyLimit h ≤ max maxBodyBuffered (h.s.maxBody.getD 0) ∧ (h.s.maxBody = none → bodyLimit h = 1048576) ∧
    (h.s.maxBody = some 0 → bodyLimit h = maxBodyBuffered) := by
  unfold bodyLimit
  split <;> simp_all [maxBodyBuffered] <;> omega

/-! ## 4. Reverse proxy wire format — RFC 9110 §7.6.1, §8.6; RFC 9112 §6.3
(nginx-tests: `proxy.t`, `proxy_chunked.t`) -/

/-- **No hop-by-hop field reaches the upstream** (RFC 9110 §7.6.1). Every forwarded client field
is one the client sent, is not hop-by-hop (`Connection`, `Keep-Alive`, `TE`, `Transfer-Encoding`,
`Upgrade`, …) nor one the proxy sets itself (`Host`, `Content-Length`, `Expect`), and is not named
in the client's `Connection` header. Names are compared as they are rendered (`cleanName`,
lower-cased), so a name that only becomes `host` on the wire is caught too. -/
theorem forwardable_spec (hs : List (Bytes × Bytes)) :
    ∀ f ∈ forwardable hs, f ∈ hs ∧ wireName f.1 ∉ hopByHop ∧ wireName f.1 ∉ connTokens hs := by
  intro f hf
  simp [forwardable] at hf
  exact hf

/-- **Exactly one `Host` towards the upstream, from the configuration.** Whatever fields the
client sent, the request to the upstream has exactly one field that renders as `Host`: the
configured upstream's. -/
theorem upstreamFields_host (host m : Bytes) (hs : List (Bytes × Bytes)) (n : Nat) :
    (upstreamFields host m hs n).filter (fun f => wireName f.1 == b!"host") = [(b!"Host", host)] := by
  have hf : (forwardable hs).filter (fun f => wireName f.1 == b!"host") = [] := by
    rw [List.filter_eq_nil_iff]
    intro f hf heq
    have := (forwardable_spec hs f hf).2.1
    simp only [beq_iff_eq] at heq
    rw [heq] at this
    exact this (by decide)
  simp only [upstreamFields, List.filter_append, hf, List.append_nil]
  have hH : wireName b!"Host" = b!"host" := by decide
  have hC : wireName b!"Connection" = b!"connection" := by decide
  have hL : wireName b!"Content-Length" = b!"content-length" := by decide
  split <;> simp [List.filter_cons, hH, hC, hL]

/-- **Content-Length towards the upstream** (RFC 9110 §8.6). The upstream request has exactly one
`Content-Length`, equal to the body's length, when there is a body or the method is POST, PUT or
PATCH (`Content-Length: 0` for an empty one); otherwise none. The client's own `Content-Length`
and `Transfer-Encoding` are never forwarded. -/
theorem upstreamFields_cl (host m : Bytes) (hs : List (Bytes × Bytes)) (n : Nat) :
    (upstreamFields host m hs n).filter (fun f => wireName f.1 == b!"content-length") =
      if n > 0 || needsLength m then [(b!"Content-Length", decDigits n)] else [] := by
  have hf : (forwardable hs).filter (fun f => wireName f.1 == b!"content-length") = [] := by
    rw [List.filter_eq_nil_iff]
    intro f hf heq
    have := (forwardable_spec hs f hf).2.1
    simp only [beq_iff_eq] at heq
    rw [heq] at this
    exact this (by decide)
  simp only [upstreamFields, List.filter_append, hf, List.append_nil]
  have hH : wireName b!"Host" = b!"host" := by decide
  have hC : wireName b!"Connection" = b!"connection" := by decide
  have hL : wireName b!"Content-Length" = b!"content-length" := by decide
  split <;> simp [List.filter_cons, hH, hC, hL]

/-- The request line sent to the upstream is one line: a single LF, at its end, given a method
and target without LF (a parsed method is a token; a routed target is made of request-target
bytes, R17). -/
theorem upstreamLine_lf (m t : Bytes) (h : ∀ c ∈ m ++ t, c ≠ 10) : (upstreamLine m t).count 10 = 1 := by
  have hm : m.count 10 = 0 := Proofs.count_lf_of_safe m (fun c hc => h c (by simp [hc]))
  have ht : t.count 10 = 0 := Proofs.count_lf_of_safe t (fun c hc => h c (by simp [hc]))
  simp only [upstreamLine, List.count_append, hm, ht]
  decide

/-- **No request splitting towards the upstream.** The upstream head has exactly one line feed
per field, plus the request line and the empty line (field names and values are cleaned by
`renderField`, R18), so no client byte can add a header or a second request. -/
theorem upstreamHead_lf (m t host : Bytes) (hs : List (Bytes × Bytes)) (n : Nat)
    (h : ∀ c ∈ m ++ t, c ≠ 10) :
    (upstreamHead m t host hs n).count 10 = (upstreamFields host m hs n).length + 2 := by
  simp only [upstreamHead, List.count_append, upstreamLine_lf m t h, Proofs.flatMap_renderField_lf]
  have : crlf.count 10 = 1 := by decide
  rw [this]; omega

/-- **No hop-by-hop field reaches the client.** Every relayed upstream field is one the upstream
sent, is not hop-by-hop or framing (`Connection`, `Transfer-Encoding`, `Content-Length`, …) or set
by the proxy (`Date`, `Server`), and is not named in the upstream's `Connection` header. -/
theorem relayable_spec (hs : List (Bytes × Bytes)) :
    ∀ f ∈ relayable hs, f ∈ hs ∧ wireName f.1 ∉ hiddenUpstream ∧ wireName f.1 ∉ connTokens hs := by
  intro f hf
  simp [relayable] at hf
  exact hf

/-- **At most one Content-Length towards the client, and it is the relayed length.** The client
head of a proxied answer carries a `Content-Length` exactly when the upstream's body has a known
length `n`, and then exactly one, equal to `n` (`relayMode` relays exactly `n` bytes; HEAD and
bodyless answers relay none). `add_header` cannot add one. -/
theorem clientFields_cl (tokens : Bool) (date : Bytes) (code : Nat) (hs : List (Bytes × Bytes))
    (fr : UpFrame) (adds : List (Bytes × Bytes)) (keep : Bool) :
    (clientFields (baseHeaders tokens date) code hs fr adds keep).filter
        (fun f => wireName f.1 == b!"content-length") =
      (match fr with | .length n => [(b!"Content-Length", decDigits n)] | _ => []) := by
  have hr : (relayable hs).filter (fun f => wireName f.1 == b!"content-length") = [] := by
    rw [List.filter_eq_nil_iff]
    intro f hf heq
    have := (relayable_spec hs f hf).2.1
    simp only [beq_iff_eq] at heq
    rw [heq] at this
    exact this (by decide)
  have ha : ((addFor adds code).filter notFraming).filter (fun f => wireName f.1 == b!"content-length") = [] := by
    rw [List.filter_eq_nil_iff]
    intro f hf heq
    simp only [List.mem_filter, notFraming, Bool.and_eq_true, bne_iff_ne, ne_eq] at hf
    simp only [beq_iff_eq] at heq
    exact hf.2.1 heq
  have hS : wireName b!"Server" = b!"server" := by decide
  have hD : wireName b!"Date" = b!"date" := by decide
  have hC : wireName b!"Connection" = b!"connection" := by decide
  have hL : wireName b!"Content-Length" = b!"content-length" := by decide
  simp only [clientFields, baseHeaders, List.filter_append, hr, ha, List.append_nil]
  cases fr <;> simp [connHeader, hS, hD, hC, hL]

/-- The client head of a proxied answer never carries `Transfer-Encoding`: a chunked upstream body
is decoded (`Dechunk`) and relayed up to the close. -/
theorem clientFields_te (tokens : Bool) (date : Bytes) (code : Nat) (hs : List (Bytes × Bytes))
    (fr : UpFrame) (adds : List (Bytes × Bytes)) (keep : Bool) :
    (clientFields (baseHeaders tokens date) code hs fr adds keep).filter
        (fun f => wireName f.1 == b!"transfer-encoding") = [] := by
  rw [List.filter_eq_nil_iff]
  intro f hf heq
  simp only [beq_iff_eq] at heq
  simp only [clientFields, baseHeaders, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with (((hb | hr) | hl) | ha) | hc
  · have hS : wireName b!"Server" = b!"server" := by decide
    have hD : wireName b!"Date" = b!"date" := by decide
    rcases hb with rfl | rfl
    · simp only [hS] at heq; revert heq; decide
    · simp only [hD] at heq; revert heq; decide
  · have := (relayable_spec hs f hr).2.1; rw [heq] at this; exact this (by decide)
  · have hL : wireName b!"Content-Length" = b!"content-length" := by decide
    cases fr <;> simp at hl; subst hl; simp only [hL] at heq; revert heq; decide
  · simp only [List.mem_filter, notFraming, Bool.and_eq_true, bne_iff_ne, ne_eq] at ha
    exact ha.2.2 heq
  · subst hc; revert heq; cases keep <;> decide

/-- **The upstream's framing is unambiguous, or the answer is 502** (RFC 9112 §6.3). A body
length is accepted only from `Content-Length` values that all parse to the same number with no
`Transfer-Encoding`; chunked only as the single coding with no `Content-Length`; read-until-close
only with neither; bodyless statuses have no body. Anything else (`upstreamFraming = none`)
is a 502. -/
theorem upstreamFraming_spec (code : Nat) (hs : List (Bytes × Bytes)) (fr : UpFrame)
    (h : upstreamFraming code hs = some fr) :
    (fr = .none ↔ bodyless code = true) ∧
    (∀ n, fr = .length n → headerVals hs b!"transfer-encoding" = [] ∧
      headerVals hs b!"content-length" ≠ [] ∧ ∀ v ∈ headerVals hs b!"content-length", parseNat? v = some n) ∧
    (fr = .chunked → headerVals hs b!"content-length" = [] ∧
      (headerVals hs b!"transfer-encoding").map (fun v => lowerB (trimWS v)) = [b!"chunked"]) ∧
    (fr = .close → headerVals hs b!"content-length" = [] ∧ headerVals hs b!"transfer-encoding" = []) := by
  unfold upstreamFraming at h
  dsimp only at h
  split at h
  · simp at h; subst h; simp_all
  · rename_i hb
    split at h
    · rename_i hte
      split at h
      · rename_i hc
        simp only [Option.some.injEq] at h; subst h
        simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hc
        simp_all
      · simp at h
    · rename_i hte
      simp only [Bool.not_eq_true', List.isEmpty_eq_false_iff, ne_eq, Decidable.not_not] at hte
      split at h
      · rename_i hcl
        simp only [Option.some.injEq] at h; subst h; simp_all
      · rename_i v vs hcl
        split at h
        · rename_i n hn
          split at h
          · rename_i hall
            simp only [Option.some.injEq] at h; subst h
            refine ⟨by simp [hb], ?_, by simp, by simp⟩
            intro n' hn'
            simp only [UpFrame.length.injEq] at hn'; subst hn'
            refine ⟨hte, by simp [hcl], ?_⟩
            intro w hw
            rw [hcl] at hw
            simp only [List.mem_cons] at hw
            rcases hw with rfl | hw
            · exact hn
            · simp only [List.all_eq_true, beq_iff_eq] at hall
              rw [hall w hw]; exact hn
          · simp at h
        · simp at h

/-- **The upstream status line is checked** (RFC 9112 §4). An accepted upstream head starts
with `HTTP/1.x`, has a three-digit status 100–599, and every field line is a token name with a
legal value (`parseFields`, as for requests). -/
theorem parseUpstreamHead_spec (head : Bytes) (code : Nat) (hs : List (Bytes × Bytes))
    (h : parseUpstreamHead head = some (code, hs)) :
    100 ≤ code ∧ code ≤ 599 ∧ ∃ line rest, headLines head = line :: rest ∧
      isPrefixB b!"HTTP/1." (splitFirst 32 line).1 = true ∧ (splitFirst 32 line).1.length = 8 ∧
      parseFields rest = some hs := by
  unfold parseUpstreamHead at h
  split at h
  · simp at h
  · rename_i line rest hl
    split at h
    · rename_i ver r hsp
      split at h
      · rename_i hv
        simp only [Bool.and_eq_true, beq_iff_eq] at hv
        dsimp only at h
        split at h
        · rename_i c hc
          split at h
          · rename_i hr
            simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hr
            cases hf : parseFields rest with
            | none => rw [hf] at h; simp at h
            | some fs =>
              rw [hf] at h
              simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              refine ⟨hr.1.2, hr.2, line, rest, hl, ?_, ?_, hf⟩
              · rw [hsp]; exact hv.1.2
              · rw [hsp]; exact hv.1.1
          · simp at h
        · simp at h
      · simp at h
    · simp at h

/-- **Interim responses are never relayed.** A final upstream answer has status 200–599 (1xx are
skipped as `interim`), parsed by `parseUpstreamHead`, with the framing of `upstreamFraming`. -/
theorem upstreamVerdict_final (head : Bytes) (code : Nat) (hs : List (Bytes × Bytes)) (fr : UpFrame)
    (h : upstreamVerdict head = .final code hs fr) :
    200 ≤ code ∧ code ≤ 599 ∧ upstreamFraming code hs = some fr ∧
      ∃ fs, parseUpstreamHead head = some (code, fs) ∧ fs = hs := by
  unfold upstreamVerdict at h
  split at h
  · simp at h
  · rename_i c fs hp
    split at h
    · simp at h
    · rename_i hc
      split at h
      · rename_i fr' hfr
        simp only [UpVerdict.final.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨by omega, (parseUpstreamHead_spec head _ _ hp).2.1, hfr, _, hp, rfl⟩
      · simp at h

/-- **Chunked decoding is exact** (RFC 9112 §7.1). Feeding the chunked encoding of any list of
well-formed chunks (hex size of at most 16 digits equal to the data length), the last chunk `0`
and the final CRLF, followed by anything, gives back exactly the chunks' data and ends in `done`
(what follows is never relayed). -/
theorem dechunk_exact (cs : List (Bytes × Bytes)) (rest : Bytes) (h : ∀ ch ∈ cs, Proofs.GoodChunk ch) :
    Dechunk.start.feed (cs.flatMap (fun ch => encodeChunk ch.1 ch.2) ++ b!"0\r\n\r\n" ++ rest) =
      (.done, cs.flatMap (·.2)) :=
  Proofs.dechunk_roundtrip cs rest h

/-- **Chunked decoding is incremental.** Feeding bytes in pieces as they arrive gives the same
state and output as feeding them at once, so it does not matter how the upstream's bytes are
split into reads. -/
theorem dechunk_incremental (s : Dechunk) (a b : Bytes) :
    s.feed (a ++ b) = ((((s.feed a).1).feed b).1, (s.feed a).2 ++ (((s.feed a).1).feed b).2) :=
  Proofs.feed_append a b s

/-- **A counted relay sends exactly the announced length.** With a known upstream length `n`, a
GET relays exactly `n` bytes (`relayMode`), whatever reads they arrive in: the first `n` bytes of
the upstream's body (`relayCounted`), and nothing of what follows; a HEAD relays nothing. -/
theorem relay_counted (head : Bool) (n : Nat) (cs : List Bytes) :
    relayMode head (.length n) = (if head then .nothing else .exactly n) ∧
      relayCounted n cs = cs.flatten.take n :=
  ⟨by cases head <;> rfl, Proofs.relayCounted_take n cs⟩

/-- **Keep-alive after a proxied answer** only when the client can tell where the body ends
(`Content-Length` or no body): a chunked or close-delimited relay closes the connection. -/
theorem proxy_keep (ka : Nat) (req : Request) (code : Nat) (fr : UpFrame)
    (h : keepAfter ka req code fr.delimited = true) : fr = .none ∨ ∃ n, fr = .length n := by
  cases fr <;> simp_all [UpFrame.delimited, keepAfter]

/-- Proxy vectors: a client's `Connection: x-secret` makes `X-Secret` hop-by-hop; the upstream
gets its own `Host`, `Connection: close` and `Content-Length: 0` for an empty POST. -/
theorem vector_proxy_fields :
    upstreamFields b!"up:8080" b!"POST" [(b!"connection", b!"x-secret"), (b!"x-secret", b!"1"),
      (b!"host", b!"evil"), (b!"accept", b!"*/*")] 0 =
      [(b!"Host", b!"up:8080"), (b!"Connection", b!"close"), (b!"Content-Length", b!"0"),
       (b!"accept", b!"*/*")] := by
  decide +kernel

/-- Upstream head vectors: a 1xx is interim; conflicting `Content-Length` values and
`Transfer-Encoding` with `Content-Length` are refused; `HTTP/2` is refused. -/
theorem vector_upstream_heads :
    upstreamVerdict b!"HTTP/1.1 100 Continue" = .interim ∧
    upstreamVerdict b!"HTTP/1.1 200 OK\r\nContent-Length: 1\r\nContent-Length: 2" = .bad ∧
    upstreamVerdict b!"HTTP/1.1 200 OK\r\nContent-Length: 1\r\nTransfer-Encoding: chunked" = .bad ∧
    upstreamVerdict b!"HTTP/2 200 OK" = .bad ∧
    upstreamVerdict b!"HTTP/1.0 200 OK\r\nTransfer-Encoding: chunked" =
      .final 200 [(b!"transfer-encoding", b!"chunked")] .chunked := by
  decide +kernel

/-! ## 5. Redirects and logs (nginx-tests: `rewrite.t`, `access_log.t`) -/

/-- A byte allowed in a log field: printable ASCII except `"`. -/
def logOk (x : UInt8) : Bool := 32 ≤ x && x < 127 && x != 34

/-- Every escaped byte is allowed in a log field (checked for all 256 bytes). -/
theorem logEscapeByte_nat : ∀ n, n < 256 → ((logEscapeByte n.toUInt8).all logOk) = true := by
  decide +kernel

/-- **Log lines cannot be forged** (CWE-117). Escaped request bytes are printable ASCII without
`"`: no CR or LF to start a new log line, no quote to end a field early. -/
theorem logEscape_safe (b : Bytes) : ∀ c ∈ logEscape b, 32 ≤ c ∧ c < 127 ∧ c ≠ 34 := by
  intro c hc
  simp only [logEscape, List.mem_flatMap] at hc
  obtain ⟨x, _, hx⟩ := hc
  have h := Proofs.byte_of_nat (fun x => (logEscapeByte x).all logOk) logEscapeByte_nat x
  simp only [List.all_eq_true] at h
  have := h c hx
  simp only [logOk, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at this
  exact ⟨this.1.1, this.1.2, this.2⟩

/-- Escaped bytes contain no line feed. -/
theorem logEscape_no_lf (b : Bytes) : (logEscape b).count 10 = 0 :=
  Proofs.count_lf_of_safe _ fun c hc h => by have := (logEscape_safe b c hc).1; subst h; exact absurd this (by decide)

/-- **One request, one access-log line.** Whatever the request line, `Referer` and
`User-Agent` carry, an access-log line has exactly one LF, at its end. -/
theorem accessLine_one_line (peer time reqLine : Bytes) (status sent : Nat) (referer ua : Option Bytes) :
    (accessLine peer time reqLine status sent referer ua).count 10 = 1 ∧
    (accessLine peer time reqLine status sent referer ua).getLast? = some 10 := by
  constructor
  · cases referer <;> cases ua <;>
      simp only [accessLine, List.count_append, logEscape_no_lf, Proofs.decDigits_no_lf] <;> decide
  · unfold accessLine
    rw [List.getLast?_append]
    simp

/-- **The redirection-cycle error message is one printable line.** The decoded `$uri` it quotes
(which may hold `%0d%0a` decoded to CR LF) is escaped. -/
theorem cycleLogLine_safe (uri : Bytes) : ∀ c ∈ cycleLogLine uri, 32 ≤ c ∧ c < 127 := by
  intro c hc
  simp only [cycleLogLine, List.mem_append] at hc
  rcases hc with (h | h) | h
  · revert c; decide
  · exact ⟨(logEscape_safe uri c h).1, (logEscape_safe uri c h).2.1⟩
  · revert c; decide

/-- The port part of an absolute redirect is empty or `:` followed by digits. -/
theorem portPart_spec (scheme : Bytes) (port : Nat) :
    portPart scheme port = [] ∨ ∃ d, portPart scheme port = 58 :: d ∧ ∀ c ∈ d, isDigit c = true := by
  unfold portPart
  by_cases hp : (port == (if scheme == b!"https" then 443 else 80)) = true
  · rw [if_pos hp]; exact Or.inl rfl
  · rw [if_neg hp]
    refine Or.inr ⟨_, rfl, fun c hc => ?_⟩
    rcases Proofs.decDigits_go_digits _ _ _ c hc with h | h
    · simp at h
    · exact h

/-- **Absolute redirects stay on the request's host** (RFC 9110 §10.2.2). A `Location` path
(`/…`) becomes `scheme://host[:port]` followed by the path, with the host and scheme the request
came in on (the host is R2-clean); anything else is kept as written. No CR or LF is added, and the
result never starts with `//` (a scheme-relative URL to another host). -/
theorem absLocation_spec (scheme host : Bytes) (port : Nat) (loc : Bytes) :
    (loc.head? = some 47 → ∃ pp, (pp = [] ∨ ∃ d, pp = 58 :: d ∧ ∀ c ∈ d, isDigit c = true) ∧
      absLocation scheme host port loc = scheme ++ b!"://" ++ host ++ pp ++ loc) ∧
    (loc.head? ≠ some 47 → absLocation scheme host port loc = loc) ∧
    ((∀ c ∈ scheme ++ host ++ loc, c ≠ 10 ∧ c ≠ 13) →
      ∀ c ∈ absLocation scheme host port loc, c ≠ 10 ∧ c ≠ 13) ∧
    (scheme ≠ [] → scheme.head? ≠ some 47 → (absLocation scheme host port loc).take 2 ≠ [47, 47]) := by
  refine ⟨fun h => ?_, fun h => ?_, fun hc => ?_, fun hs hs2 => ?_⟩
  · unfold absLocation
    rw [if_pos (by simp [h])]
    exact ⟨_, portPart_spec scheme port, rfl⟩
  · unfold absLocation
    rw [if_neg (by simpa using h)]
  · unfold absLocation
    split
    · intro c hm
      simp only [List.mem_append] at hm
      rcases hm with (((h1 | h2) | h3) | h4) | h5
      · exact hc c (by simp [h1])
      · revert c; decide
      · exact hc c (by simp [h3])
      · rcases portPart_spec scheme port with h | ⟨d, hd, hdig⟩
        · rw [h] at h4; simp at h4
        · rw [hd] at h4
          simp only [List.mem_cons] at h4
          rcases h4 with rfl | h4
          · decide
          · have := hdig c h4
            simp only [isDigit, Bool.and_eq_true, decide_eq_true_eq] at this
            constructor <;> (intro h; subst h; simp at this)
      · exact hc c (by simp [h5])
    · exact fun c h => hc c (by simp [h])
  · unfold absLocation
    split
    · obtain ⟨x, xs, rfl⟩ := List.exists_cons_of_ne_nil hs
      simp only [List.head?_cons, ne_eq, Option.some.injEq] at hs2
      cases xs with
      | nil => simp [hs2]
      | cons y ys => simp [hs2]
    · rename_i hl
      intro h2
      have : loc.head? = some 47 := by
        cases loc with
        | nil => simp at h2
        | cons a as => simp at h2 ⊢; exact h2.1
      simp [this] at hl

/-! ## 6. Small wire decisions the shell makes through the pure layer -/

/-- The interim `100 Continue` is exactly the status line and an empty line (RFC 9110 §15.2.1);
the shell sends it only for `Request.wants100Continue` (HTTP/1.1, R26) while the body is pending
(`Frame.needBody`). -/
theorem continueWire_bytes : continueWire = b!"HTTP/1.1 100 Continue\r\n\r\n" := by decide

/-- An upstream that fails before its head was relayed is answered 504 when it timed out and 502
otherwise; once a head was relayed, nothing else is sent (the shell closes). -/
theorem upstreamErrorCode_spec (e : UpFailure) :
    upstreamErrorCode e = (if e = .timeout then 504 else 502) := by
  cases e <;> rfl

/-- Plain HTTP on a TLS port is answered 400, with nginx's page. -/
theorem plainOnTls_400 (h : HttpConf) :
    plainOnTlsFinal h = .simple 400 b!"text/html" (plainOnTlsPage h.serverTokens) [] := rfl

/-- `Server` and `Date` are the base fields of every response; the date is the shell's clock,
formatted by `httpDate`. -/
theorem baseHeaders_spec (tokens : Bool) (date : Bytes) :
    baseHeaders tokens date = [(b!"Server", serverName tokens), (b!"Date", date)] := rfl

end LeanNginx.Spec
