import LeanNginx.Spec
import LeanNginx.Proofs.Core
/-!
# leannginx specification: the pure core in more detail

More specs of the pure core (`Bytes`, `Uri`, `Http`, `Route`, `Response`), in the style of
`Spec.lean`: statements over all inputs, each with a docstring saying what it guarantees, and
kernel-checked vectors (`decide +kernel`). Supporting lemmas are in `Proofs/Core.lean`. The axiom
audit (`LeanNginx/Audit.lean`) covers every theorem of this file.
-/

set_option linter.unusedSimpArgs false

namespace LeanNginx.Spec
open LeanNginx LeanNginx.Proofs

/-! ## 1. Request heads (RFC 9112) -/

/-- **The request is what the head says.** For an accepted request, the head's first line is
exactly `method SP target SP version` (split at single spaces), the version reads as `r.minor`,
the target parses to `r.path`/`r.query`, and `r.headers` is exactly the remaining lines parsed one
by one as `name: value` fields, in order: nothing is dropped, merged or invented. -/
theorem parseRequest_head_lines (head : Bytes) (r : Request) (h : parseRequest head = .ok r) :
    ∃ line rest v thost, headLines head = line :: rest ∧
      splitOnByte 32 line = [r.method, r.target, v] ∧
      parseVersion v = .ok r.minor ∧ parseTarget r.target = .ok (thost, r.path, r.query) ∧
      rest.mapM parseField = some r.headers := by
  obtain ⟨line, rest, v, thost, hl, hs, _, hv, ht, hf, _⟩ := parseRequest_shape head r h
  refine ⟨line, rest, v, thost, hl, hs, hv, ht, ?_⟩
  rw [← hf]
  clear hf hl
  induction rest with
  | nil => rfl
  | cons l ls ih =>
    simp only [List.mapM_cons, parseFields, ih]

/-- **Field names are lower case.** Every header name of an accepted request is already lower
case (`lowerB` leaves it unchanged), so a lookup by a lower-case name finds the field whatever
case the client used. -/
theorem parseRequest_names_lower (head : Bytes) (r : Request) (h : parseRequest head = .ok r) :
    ∀ f ∈ r.headers, lowerB f.1 = f.1 := by
  obtain ⟨_, rest, _, _, _, _, _, _, _, hf, _⟩ := parseRequest_shape head r h
  exact parseFields_lower rest r.headers hf

/-- **No `Content-Length`, no body.** An accepted request without a `Content-Length` field has
content length 0 (there is no `Transfer-Encoding` either: `parseRequest_no_transfer_encoding`). -/
theorem parseRequest_no_content_length (head : Bytes) (r : Request) (h : parseRequest head = .ok r)
    (hn : headerVals r.headers b!"content-length" = []) : r.contentLength = 0 :=
  parseContentLength_none _ _ (parseRequest_ok head r h).2.2.2.2.1 hn

/-- **No duplicate singleton fields.** An accepted request carries each of `Host`,
`Authorization`, `If-Modified-Since`, `If-Unmodified-Since`, `If-Match`, `If-None-Match`,
`If-Range` and `Expect` at most once (nginx: 400 "client sent duplicate header line"), so the
value the server acts on is the only one a front proxy could have seen. -/
theorem parseRequest_singletons (head : Bytes) (r : Request) (h : parseRequest head = .ok r) :
    ∀ n ∈ singletonFields, (headerVals r.headers n).length ≤ 1 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hsg, _⟩ := parseRequest_shape head r h
  exact singletonsOk_at_most_one _ hsg

/-- **HTTP/1.1 carries exactly one `Host` field** (RFC 9112 §3.2: a server MUST respond 400 to an
HTTP/1.1 request that lacks one or has more than one). -/
theorem parseRequest_http11_host (head : Bytes) (r : Request) (h : parseRequest head = .ok r)
    (hm : r.minor = 1) : ∃ hv, headerVals r.headers b!"host" = [hv] := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hh, _⟩ := parseRequest_shape head r h
  exact parseHost_some_header _ _ _ _ hh hm

/-- **The path of an accepted request starts with `/`**, for origin-form and absolute-form
targets alike. -/
theorem parseRequest_path_rooted (head : Bytes) (r : Request) (h : parseRequest head = .ok r) :
    r.path.head? = some 47 := by
  obtain ⟨_, _, _, _, _, _, _, _, ht, _⟩ := parseRequest_shape head r h
  exact parseTarget_path_slash _ _ _ _ ht

/-- **`$request_uri` is origin-form.** `Request.originTarget` (what the server uses for
`$request_uri`) always starts with `/`: for `GET http://evil.com/x HTTP/1.1` it is `/x`, so
`return 301 https://$server_name$request_uri;` cannot be turned into a redirect to a host the
client names. -/
theorem parseRequest_originTarget_rooted (head : Bytes) (r : Request)
    (h : parseRequest head = .ok r) : r.originTarget.head? = some 47 := by
  have hp := parseRequest_path_rooted head r h
  unfold Request.originTarget
  cases r.query with
  | none => exact hp
  | some q =>
    cases hpath : r.path with
    | nil => rw [hpath] at hp; simp at hp
    | cons c rest => rw [hpath] at hp; simpa using hp

/-- **An origin-form target is `$request_uri` unchanged**: when the client sent `/p?q`, the
path and query read back as exactly the bytes sent (`path ++ ?query`, nothing decoded or
dropped). -/
theorem parseRequest_originTarget_origin (head : Bytes) (r : Request)
    (h : parseRequest head = .ok r) (ht : r.target.head? = some 47) :
    r.originTarget = r.target ∧ withQuery r.path r.query = r.target := by
  obtain ⟨_, _, _, _, _, _, _, _, hpt, _⟩ := parseRequest_shape head r h
  have := (parseTarget_origin _ _ _ _ hpt ht).2
  refine ⟨?_, this⟩
  rw [← this]
  unfold Request.originTarget withQuery
  cases r.query <;> simp

/-- An origin-form target is split at its first `?`: `path ++ ?query` is the target again. -/
theorem splitTarget_recon (t : Bytes) : withQuery (splitTarget t).1 (splitTarget t).2 = t :=
  withQuery_split t

/-- `splitFirst` reconstruction: the input is the part before the first separator, the separator
and the rest; the first part never contains the separator. -/
theorem splitFirst_spec (sep : UInt8) (b a : Bytes) (s : Option Bytes)
    (h : splitFirst sep b = (a, s)) :
    sep ∉ a ∧ (s = none → b = a) ∧ (∀ r, s = some r → b = a ++ sep :: r) := by
  cases s with
  | none =>
    obtain ⟨h1, h2⟩ := splitFirst_none sep b a h
    exact ⟨h2, fun _ => h1, fun _ e => by cases e⟩
  | some r =>
    obtain ⟨h1, h2⟩ := splitFirst_some sep b a r h
    exact ⟨h2, fun e => absurd e (by simp), fun r' e => by injection e with e; subst e; exact h1⟩

/-- `$request_uri`: absolute-form targets lose scheme and authority, origin-form targets are kept
as sent; a missing path is `/`. -/
theorem vector_request_uri :
    (parseRequest b!"GET http://evil.com/x?y HTTP/1.1\r\nHost: a").toOption.map
      Request.originTarget = some b!"/x?y" ∧
    (parseRequest b!"GET http://evil.com HTTP/1.1\r\nHost: a").toOption.map
      Request.originTarget = some b!"/" ∧
    (parseRequest b!"GET /a%20b?c=d HTTP/1.1\r\nHost: a").toOption.map
      Request.originTarget = some b!"/a%20b?c=d" := by
  decide +kernel

/-- Duplicate singleton fields are 400 (nginx: "client sent duplicate header line"); repeated
list fields (`Accept-Encoding`, `Range`) are not. -/
theorem vector_duplicate_fields :
    parseRequest b!"GET / HTTP/1.1\r\nHost: a\r\nAuthorization: Basic eDp5\r\nauthorization: Basic eDp6" = .error 400 ∧
    parseRequest b!"GET / HTTP/1.1\r\nHost: a\r\nIf-None-Match: \"x\"\r\nIf-None-Match: \"y\"" = .error 400 ∧
    parseRequest b!"GET / HTTP/1.1\r\nHost: a\r\nIf-Modified-Since: x\r\nIf-Modified-Since: x" = .error 400 ∧
    parseRequest b!"GET / HTTP/1.1\r\nHost: a\r\nIf-Range: x\r\nIf-Range: y" = .error 400 ∧
    parseRequest b!"GET / HTTP/1.0\r\nExpect: 100-continue\r\nExpect: 100-continue" = .error 400 ∧
    (parseRequest b!"GET / HTTP/1.1\r\nHost: a\r\nAccept-Encoding: gzip\r\nAccept-Encoding: br").toOption.isSome = true ∧
    (parseRequest b!"GET / HTTP/1.1\r\nHost: a\r\nRange: bytes=0-1\r\nRange: bytes=0-1").toOption.isSome = true := by
  decide +kernel

/-- HTTP/1.2 … 1.9 are served as HTTP/1.1 (RFC 9110 §2.5); HTTP/2.0 and HTTP/0.9 are 505. -/
theorem vector_minor_versions :
    (parseRequest b!"GET / HTTP/1.2\r\nHost: a").toOption.map (·.minor) = some 1 ∧
    (parseRequest b!"GET / HTTP/1.9\r\nHost: a").toOption.map (·.minor) = some 1 ∧
    parseRequest b!"GET / HTTP/1.9" = .error 400 ∧
    parseRequest b!"GET / HTTP/2.0\r\nHost: a" = .error 505 ∧
    parseRequest b!"GET / HTTP/0.9\r\nHost: a" = .error 505 ∧
    parseRequest b!"GET / HTTP/1.x\r\nHost: a" = .error 400 := by
  decide +kernel

/-! ## 2. Numbers -/

/-- **Decimal digits read back.** `parseNat?` reads the bytes `decDigits n` writes as `n`, for
every `n` with at most 18 digits. So a `Content-Length`, `Content-Range` or status code the
server writes with `decDigits` states exactly the number it means (R19, R20). -/
theorem parseNat_decDigits_roundtrip (n : Nat) (h : n < 10 ^ 18) :
    parseNat? (decDigits n) = some n :=
  parseNat_decDigits n h

/-! ## 3. Paths -/

/-- **Normalisation is faithful.** A path made of safe segments, percent-encoded as the server
writes it in a `Location` header, normalises back to exactly those segments as a file path. (So
`normalizePath` cannot be a function that, say, always returns the root: R3 alone would allow
that.) -/
theorem normalizePath_encode_join (segs : List Bytes) (hs : ∀ s ∈ segs, Safe s) (hne : segs ≠ []) :
    normalizePath (percentEncode (joinSegs segs)) = some ⟨segs, false⟩ := by
  have hj : ∃ rest, joinSegs segs = 47 :: rest := by
    cases segs with
    | nil => exact absurd rfl hne
    | cons a r => exact ⟨_, rfl⟩
  obtain ⟨rest, hrest⟩ := hj
  have henc : percentEncode (joinSegs segs) = 47 :: percentEncode rest := by
    rw [hrest]; simp [percentEncode]; decide
  rw [henc]
  simp only [normalizePath]
  rw [← henc, percentDecode_percentEncode]
  exact normalizeDecoded_join segs hs hne

/-! ## 4. Locations -/

/-- **`^~` beats every regex.** If no exact location equals the URI and the longest matching
prefix location is a `^~` one (strictly longer than every other matching prefix location), it is
chosen, whatever regex locations match. -/
theorem selectLocation_noRegex_wins (locs : List Location) (uri : Bytes) (p : Location)
    (hex : ∀ l ∈ locs, ¬ (l.kind = .exact ∧ l.uri = uri))
    (hp : p ∈ locs) (hk : p.kind = .noRegex) (hm : isPrefixB p.uri uri = true)
    (hmax : ∀ l ∈ locs, isPrefixLoc l = true → isPrefixB l.uri uri = true →
      l = p ∨ l.uri.length < p.uri.length) :
    selectLocation locs uri = some p := by
  unfold selectLocation
  have hfind : locs.find? (fun l => l.kind == .exact && l.uri == uri) = none := by
    rw [List.find?_eq_none]
    intro l hl e
    simp only [Bool.and_eq_true, beq_iff_eq] at e
    exact hex l hl e
  rw [hfind]
  have hpl : isPrefixLoc p = true := by simp [isPrefixLoc, hk]
  rw [longest_eq _ p (List.mem_filter.mpr ⟨hp, by simp [hpl, hm]⟩) (by
    intro l hl
    obtain ⟨hl1, hl2⟩ := List.mem_filter.mp hl
    simp only [Bool.and_eq_true] at hl2
    exact hmax l hl1 hl2.1 hl2.2)]
  simp [hk]

/-! ## 5. Routing answers -/

/-- **Where a redirect comes from.** Routing answers with a redirect only for a `return` with a
redirect code (`301 302 303 307 308`) whose text, with variables expanded, is the `Location`;
or for a directory requested without its trailing slash, which is redirected to the same path
with `/` (percent-encoded) and the request's own query. No other redirect exists, so no other
input can steer a `Location` header. -/
theorem route_redirect_origin (h : HttpConf) (sv : Server) (req : Request) (v : Vars) (np : NPath)
    (o : Bytes → Option Kind) (c : Nat) (loc : Bytes)
    (hr : (route h sv req v np).run o = .redirect c loc) :
    let l := (selectLocation sv.locations np.uri).getD defaultLocation
    (∃ t, (sv.ret = some (c, some t) ∨ (sv.ret = none ∧ l.ret = some (c, some t))) ∧
      redirectCodes.contains c = true ∧ loc = expand v t) ∨
    (sv.ret = none ∧ l.ret = none ∧ c = 301 ∧
      loc = withQuery (percentEncode (np.uri ++ [47])) req.query) := by
  intro l
  let P : Action → Prop := fun a => ∀ c loc, a = .redirect c loc →
    (∃ t, (sv.ret = some (c, some t) ∨ (sv.ret = none ∧ l.ret = some (c, some t))) ∧
      redirectCodes.contains c = true ∧ loc = expand v t) ∨
    (sv.ret = none ∧ l.ret = none ∧ c = 301 ∧
      loc = withQuery (percentEncode (np.uri ++ [47])) req.query)
  have hends : (route h sv req v np).Ends P := by
    apply route_ends P
    · intro r hs c loc ha
      obtain ⟨t, rfl, hc, hl⟩ := retAction_redirect v r c loc ha
      exact Or.inl ⟨t, Or.inl hs, hc, hl⟩
    · intro r hs hl c loc ha
      obtain ⟨t, rfl, hc, hl'⟩ := retAction_redirect v r c loc ha
      exact Or.inl ⟨t, Or.inr ⟨hs, hl⟩, hc, hl'⟩
    · intro up t; simp only [P]; intro c loc ha; cases ha
    · intro p s m; simp only [P]; intro c loc ha; cases ha
    · intro np q; simp only [P]; intro c loc ha; cases ha
    · intro p; simp only [P]; intro c loc ha; cases ha
    · intro c' _ _; simp only [P]; intro c loc ha; cases ha
    · intro hs hl; simp only [P]; intro c loc ha; cases ha; exact Or.inr ⟨hs, hl, rfl, rfl⟩
  exact ends_run P o _ hends c loc hr

/-- **Error statuses from routing are error statuses.** Every `.error c` routing produces is a
4xx/5xx status (400, 403, 404, 405, 500, or a `try_files … =code` in 400–599), unless it is a
`return c;` without text, which answers with the configured code. -/
theorem route_error_code (h : HttpConf) (sv : Server) (req : Request) (v : Vars) (np : NPath)
    (o : Bytes → Option Kind) (c : Nat) (hr : (route h sv req v np).run o = .error c) :
    let l := (selectLocation sv.locations np.uri).getD defaultLocation
    (400 ≤ c ∧ c ≤ 599) ∨ sv.ret = some (c, none) ∨ (sv.ret = none ∧ l.ret = some (c, none)) := by
  intro l
  let P : Action → Prop := fun a => ∀ c, a = .error c →
    (400 ≤ c ∧ c ≤ 599) ∨ sv.ret = some (c, none) ∨ (sv.ret = none ∧ l.ret = some (c, none))
  have hends : (route h sv req v np).Ends P := by
    apply route_ends P
    · intro r hs c ha
      rw [retAction_error v r c ha] at hs
      exact Or.inr (Or.inl hs)
    · intro r hs hl c ha
      rw [retAction_error v r c ha] at hl
      exact Or.inr (Or.inr ⟨hs, hl⟩)
    · intro up t; simp only [P]; intro c ha; cases ha
    · intro p s m; simp only [P]; intro c ha; cases ha
    · intro np q; simp only [P]; intro c ha; cases ha
    · intro p; simp only [P]; intro c ha; cases ha
    · intro c' hc1 hc2; simp only [P]; intro c ha; cases ha; exact Or.inl ⟨hc1, hc2⟩
    · intro _ _; simp only [P]; intro c ha; cases ha
  exact ends_run P o _ hends c hr

/-- **`try_files … =code` is an error status.** Whatever the entry expands to, the status is in
400–599: a code outside that range, or not a number, is 500. -/
theorem tryFilesCode_error (c : Bytes) : 400 ≤ tryFilesCode c ∧ tryFilesCode c ≤ 599 :=
  tryFilesCode_range c

theorem vector_try_files_code :
    tryFilesCode b!"404" = 404 ∧ tryFilesCode b!"503" = 503 ∧ tryFilesCode b!"200" = 500 ∧
    tryFilesCode b!"301" = 500 ∧ tryFilesCode b!"abc" = 500 ∧ tryFilesCode [] = 500 := by
  decide +kernel

/-! ## 6. Ranges (RFC 9110 §14) -/

/-- **`bytes=first-last` as RFC 9110 §14.1.2 says.** A range whose last position is before its
first is invalid and ignored (the whole file, 200); a first position at or past the end is
unsatisfiable (416); otherwise the range is `first` to `last`, cut at the end of the file. -/
theorem resolveRange_first_last_spec (size : Nat) (a b : Bytes) (s e : Nat)
    (ha : parseNat? a = some s) (hb : parseNat? b = some e) :
    resolveRange size (b!"bytes=" ++ a ++ 45 :: b) =
      if e < s then .full else if size ≤ s then .unsat else .part s (min e (size - 1)) :=
  resolveRange_first_last size a b s e ha hb

/-- Conformance: an in-file `first-last` range is served as asked, cut at the end of the file. -/
theorem resolveRange_conform (size : Nat) (a b : Bytes) (s e : Nat)
    (ha : parseNat? a = some s) (hb : parseNat? b = some e) (hs : s < size) (hse : s ≤ e) :
    resolveRange size (b!"bytes=" ++ a ++ 45 :: b) = .part s (min e (size - 1)) := by
  rw [resolveRange_first_last size a b s e ha hb]
  have h1 : ¬ e < s := by omega
  have h2 : ¬ size ≤ s := by omega
  simp [h1, h2]

/-- `bytes=2000-1000` is invalid (ignored, 200), not unsatisfiable, also past the end. -/
theorem vector_range_invalid :
    resolveRange 1000 b!"bytes=2000-1000" = .full ∧
    resolveRange 1000 b!"bytes=500-100" = .full ∧
    resolveRange 1000 b!"bytes=2000-3000" = .unsat ∧
    resolveRange 1000 b!"bytes=999-999" = .part 999 999 := by
  decide +kernel

/-! ## 7. gzip negotiation (RFC 9110 §12.5.3) -/

/-- **An explicit `gzip;q=0` refuses gzip**, whatever else the client lists (`*` stands only for
codings not listed by name). -/
theorem acceptsGzip_refused (hs : List (Bytes × Bytes)) (i : Bytes × List Bytes)
    (hi : i ∈ aeItems hs) (hg : i.1 = b!"gzip") (hr : aeRefused i.2 = true) :
    acceptsGzip hs = false :=
  acceptsGzip_refused' hs i hi hg hr

/-- gzip is only chosen when some `Accept-Encoding` item names `gzip` or `*` without `q=0`. -/
theorem acceptsGzip_sound (hs : List (Bytes × Bytes)) (h : acceptsGzip hs = true) :
    ∃ i ∈ aeItems hs, (i.1 = b!"gzip" ∨ i.1 = b!"*") ∧ aeRefused i.2 = false :=
  acceptsGzip_sound' hs h

/-- Without `gzip` listed by name, a `*` without `q=0` decides. -/
theorem acceptsGzip_star (hs : List (Bytes × Bytes)) (hno : ∀ i ∈ aeItems hs, i.1 ≠ b!"gzip") :
    acceptsGzip hs = (aeItems hs).any fun i => i.1 == b!"*" && !aeRefused i.2 :=
  acceptsGzip_star' hs hno

theorem vector_accept_encoding_q0 :
    acceptsGzip [(b!"accept-encoding", b!"gzip;q=0, *")] = false ∧
    acceptsGzip [(b!"accept-encoding", b!"*, GZIP; Q=0.000")] = false ∧
    acceptsGzip [(b!"accept-encoding", b!"*;q=0")] = false ∧
    acceptsGzip [(b!"accept-encoding", b!"gzip;q=0.001")] = true ∧
    acceptsGzip [(b!"accept-encoding", b!"br"), (b!"accept-encoding", b!"gzip;q=0")] = false ∧
    acceptsGzip [(b!"accept-encoding", b!"br;q=0, *")] = true := by
  decide +kernel

end LeanNginx.Spec
