import LeanNginx.Spec
import LeanNginx.SpecProxy2

/-!
# Request lines refused at once, and the status for a method that is not allowed

* `requestLineError`: the status the request line alone decides. The shell asks `earlyReject`
  while the head is incomplete, so a version-less line (HTTP/0.9) or any other unusable request
  line is answered as soon as the line is complete, not after `client_header_timeout`. The specs
  say the early answer is the one the complete head would get, whatever follows the line, and
  that no request the parser accepts is refused early.
* `knownMethod`: in a location that serves files, a method other than GET and HEAD is 405 when
  it is one of the standard methods and 501 otherwise (RFC 9110 §9.1, §15.6.2).

nginx-tests: `http_method.t`, `http_request_line.t` (in spirit; nginx answers 400 or 405 where
leannginx answers 501, and serves HTTP/0.9).
-/

namespace LeanNginx.Spec
open LeanNginx LeanNginx.Proofs

/-! ## The request line decides alone -/

/-- **A refused request line refuses the head, with the same status.** If the first line of a
head is refused by `requestLineError` with status `e`, `parseRequest` answers `e` for the whole
head, whatever lines follow. -/
theorem requestLineError_parseRequest (head line : Bytes) (rest : List Bytes) (e : Nat)
    (hl : headLines head = line :: rest) (he : requestLineError line = some e) :
    parseRequest head = .error e := by
  unfold parseRequest
  rw [hl]
  unfold requestLineError at he
  split at he
  · rename_i m t v hsp
    simp only [hsp]
    split at he
    · simp_all
    · split at he
      · simp_all
      · split at he
        · simp_all
        · cases he
  · cases he
    split <;> simp_all

/-- **The same, on the bytes received.** If the bytes up to the first line feed (`line`, which
holds none) are a refused request line once the carriage return is dropped, every head that
starts with that line is refused with the same status: what the client sends after it cannot
change the answer, so answering at once is answering the same. -/
theorem requestLineError_any_rest (line rest : Bytes) (e : Nat) (hlf : (10 : UInt8) ∉ line)
    (he : requestLineError (stripCR line) = some e) :
    parseRequest (line ++ 10 :: rest) = .error e := by
  apply requestLineError_parseRequest _ (stripCR line) ((splitOnByte 10 rest).map stripCR) e _ he
  unfold headLines
  rw [splitOnByte_append_sep 10 rest line hlf]
  rfl

/-- **No accepted request is refused early.** If `parseRequest` accepts a head, its first line is
not refused by `requestLineError`. -/
theorem parseRequest_ok_requestLine (head : Bytes) (r : Request) (line : Bytes) (rest : List Bytes)
    (hl : headLines head = line :: rest) (h : parseRequest head = .ok r) :
    requestLineError line = none := by
  cases hre : requestLineError line with
  | none => rfl
  | some e => rw [requestLineError_parseRequest head line rest e hl hre] at h; cases h

/-- **`earlyReject` answers only for a complete, refused first line.** Its status is
`requestLineError` of the bytes between the leading empty lines and a line feed that has been
received. -/
theorem earlyReject_spec (buf : ByteArray) (code s e : Nat) (h : earlyReject buf = some (code, s, e)) :
    s = skipNL buf 0 ∧ e = lineEnd buf s ∧ e < buf.size ∧
    requestLineError (stripCR (buf.extract s e).data.toList) = some code := by
  unfold earlyReject at h
  simp only at h
  split at h
  · rename_i hlt
    cases hre : requestLineError (stripCR (buf.extract (skipNL buf 0) (lineEnd buf (skipNL buf 0))).data.toList) with
    | none => rw [hre] at h; cases h
    | some c =>
      rw [hre] at h
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨rfl, rfl, hlt, hre⟩
  · cases h

/-- A version-less request line (HTTP/0.9) and other unusable lines are refused; usable ones are
not. -/
theorem vector_requestLineError :
    requestLineError b!"GET /health" = some 400 ∧
    requestLineError b!"GET / HTTP/1.1" = none ∧
    requestLineError b!"GET / HTTP/1.0" = none ∧
    requestLineError b!"GET http://h/x HTTP/1.1" = none ∧
    requestLineError b!"GET / HTTP/2.0" = some 505 ∧
    requestLineError b!"GET  / HTTP/1.1" = some 400 ∧
    requestLineError b!"GET / HTTP/1.1 " = some 400 ∧
    requestLineError b!"G(T / HTTP/1.1" = some 400 ∧
    requestLineError b!"GET x HTTP/1.1" = some 400 ∧
    requestLineError b!"" = some 400 := by
  decide +kernel

/-! ## 405 or 501 -/

/-- **A file location answers 405 to a known method it does not allow and 501 to an unknown
one.** In a server without `return`, for a location with neither `return` nor `proxy_pass`, a
request whose method is neither GET nor HEAD is answered 405 when the method is one of
`knownMethod` and 501 otherwise, before any file is looked at. -/
theorem route_method_status (h : HttpConf) (sv : Server) (req : Request) (v : Vars) (np : NPath)
    (o : Bytes → Option Kind) (hs : sv.ret = none)
    (hr : ((selectLocation sv.locations np.uri).getD defaultLocation).ret = none)
    (hp : ((selectLocation sv.locations np.uri).getD defaultLocation).proxy = none)
    (hg : req.method ≠ b!"GET") (hh : req.method ≠ b!"HEAD") :
    (route h sv req v np).run o = .error (if knownMethod req.method then 405 else 501) := by
  unfold route
  simp only [hs, hr, hp]
  have : (req.method == b!"GET" || req.method == b!"HEAD") = false := by
    simp [hg, hh]
  simp [this, Step.run]

/-- **405 only for a standard method, 501 only for another.** `knownMethod` holds exactly for
the nine standard method names, in upper case. -/
theorem knownMethod_iff (m : Bytes) :
    knownMethod m = true ↔
      m = b!"GET" ∨ m = b!"HEAD" ∨ m = b!"POST" ∨ m = b!"PUT" ∨ m = b!"DELETE" ∨
      m = b!"CONNECT" ∨ m = b!"OPTIONS" ∨ m = b!"TRACE" ∨ m = b!"PATCH" := by
  simp [knownMethod]

/-- POST and DELETE on a file are 405; `get` (methods are case-sensitive) and `PURGE` are 501. -/
theorem vector_method_status :
    tRoute b!"POST" b!"/index.html" = some (.error 405) ∧
    tRoute b!"DELETE" b!"/index.html" = some (.error 405) ∧
    tRoute b!"get" b!"/index.html" = some (.error 501) ∧
    tRoute b!"PURGE" b!"/index.html" = some (.error 501) ∧
    tRoute b!"HEAD" b!"/index.html" = some (.file b!"/srv/www/index.html" 10 0) := by
  decide +kernel

end LeanNginx.Spec
