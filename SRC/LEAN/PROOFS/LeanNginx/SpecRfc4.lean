import LeanNginx.SpecRfc3
import LeanNginx.SpecGrammar
/-!
# RFC rows of the third round (R71)

Entity tags of files changed in the current second (RFC 9110 §8.8.1, §8.8.3), conditional fields
of methods that select no representation (§13.2.1), preconditions after the normal checks
(§13.2.1), `Vary` on a 206 (§15.3.7), and the fields a configuration may not add (§7.6.1).
-/
namespace LeanNginx.Spec
open LeanNginx LeanNginx.Proofs

/-- **A file changed in the current second gets a weak entity tag** (RFC 9110 §8.8.1: the tag is
built from a one-second modification time, so it is not a strong validator then). The tag a
file's answer carries is `fileTag (gz || sameSecond mtime now)`: `W/"…"` whenever the
modification time is not before the current second. -/
theorem fileTag_sameSecond (gz : Bool) (size : Nat) (mtime now : Int) (h : now ≤ mtime) :
    fileTag (gz || sameSecond mtime now) size mtime = weakEtag (etag size mtime) := by
  have : sameSecond mtime now = true := by simp [sameSecond, h]
  simp [fileTag, this]

/-- An older file's uncompressed answer keeps nginx's strong tag. -/
theorem fileTag_older (size : Nat) (mtime now : Int) (h : mtime < now) :
    fileTag (false || sameSecond mtime now) size mtime = etag size mtime := by
  have : sameSecond mtime now = false := by simp [sameSecond]; omega
  simp [fileTag, this]

/-- **A multipart 206 carries the `Vary` of the 200** (RFC 9110 §15.3.7): the `Vary` field the
200 to the request without `Range` would carry. (`filePlan_plain` says the same for a one-range
206.) -/
theorem filePlan_multipart_vary (types : List (Bytes × Bytes)) (req : Request) (path : Bytes)
    (size : Nat) (mtime now : Int) (eff : Settings) (m : Bytes) (sz : Nat) (hs : List (Bytes × Bytes))
    (ps : List (Nat × Nat)) (sb : Bool)
    (h : filePlan types req path size mtime now eff none = .multipart m sz hs ps sb) :
    ∃ mime, ∀ f ∈ fileVary (gzipApplies eff (withoutRange req) mime size) (eff.gzipVary.getD false),
      f ∈ hs := by
  simp only [filePlan] at h
  split at h
  · simp at h
  · (repeat' split at h) <;> first
      | (simp only [FilePlan.multipart.injEq] at h
         exact ⟨mimeFor types (eff.defaultType.getD b!"text/plain") path, fun f hf => by
           rw [← h.2.2.1]; exact List.mem_append_left _ (List.mem_append_right _ hf)⟩)
      | (simp [plainPlan] at h; done)
      | (simp at h; done)

/-- **CONNECT, OPTIONS and TRACE ignore conditional fields** (RFC 9110 §13.2.1): for these
methods, two requests that differ only in their fields, with the same `Authorization`, get the
same answer; in particular `If-Match`, `If-None-Match`, `If-Modified-Since` and
`If-Unmodified-Since` change nothing (nginx evaluates them for a `return` text). -/
theorem answerRequest_noSelection (h : HttpConf) (port : Nat) (tls : Bool) (sni : Option Bytes)
    (req : Request) (vars : Server → Vars) (users : Bytes → List (Bytes × Bytes))
    (hs : List (Bytes × Bytes)) (hm : noSelection req.method = true)
    (ha : header? hs b!"authorization" = header? req.headers b!"authorization") :
    answerRequest h port tls sni { req with headers := hs } vars users =
      answerRequest h port tls sni req vars users :=
  answerRequest_headers h port tls sni req vars users hs ha (by simp [condOutcome, hm])

theorem noSelection_methods :
    noSelection b!"CONNECT" = true ∧ noSelection b!"OPTIONS" = true ∧ noSelection b!"TRACE" = true ∧
    noSelection b!"GET" = false ∧ noSelection b!"HEAD" = false ∧ noSelection b!"POST" = false := by
  decide

/-- **The connection-specific fields of RFC 9110 §7.6.1 cannot be added by `add_header`**: they
are in `framingHeaders`, which `nginx -t` refuses as `add_header` names (R28). -/
theorem framingHeaders_connection_specific :
    ∀ n ∈ [b!"connection", b!"keep-alive", b!"te", b!"upgrade", b!"transfer-encoding",
      b!"proxy-connection"], n ∈ framingHeaders := by
  decide

/-- **No `return` answers 401** (RFC 9110 §11.6.1: a 401 carries a challenge, which only
`auth_basic` gives, R32): `nginx -t` refuses `return 401` (nginx accepts it). -/
theorem parseReturn_not401 (args : List Bytes) (c : Nat) (t : Option Bytes)
    (h : parseReturn args = .ok (c, t)) : c ≠ 401 := by
  unfold parseReturn at h
  (repeat' split at h) <;> simp_all [returnCodeOk] <;> omega

/-- **No `try_files … =code` answers 401**: `=401` answers 500, as a code nginx cannot use. -/
theorem tryFilesCode_ne_401 (c : Bytes) : tryFilesCode c ≠ 401 := by
  unfold tryFilesCode
  split
  · split <;> simp_all
  · simp

/-- **No `limit_req_status`/`limit_conn_status` is 401**: `nginx -t` refuses it. -/
theorem limitStatusArg_ne_401 (d : Directive) (n : Nat) (h : limitStatusArg d = .ok n) : n ≠ 401 := by
  unfold limitStatusArg at h
  simp only [bind, Except.bind] at h
  split at h
  · simp at h
  · split at h
    · split at h
      · rename_i hc; simp only [pure, Except.pure, Except.ok.injEq] at h; subst h; simp_all
      · simp at h
    · simp at h

theorem refused_401_vectors :
    parseReturn [b!"401"] = .error "invalid return code" ∧ tryFilesCode b!"401" = 500 ∧
    parseReturn [b!"403"] = .ok (403, none) := by decide

end LeanNginx.Spec
