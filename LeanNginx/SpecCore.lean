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
the target (without its fragment, `dropFragment`) parses to `r.path`/`r.query`, and `r.headers` is exactly the remaining lines parsed one
by one as `name: value` fields, in order: nothing is dropped, merged or invented. -/
theorem parseRequest_head_lines (head : Bytes) (r : Request) (h : parseRequest head = .ok r) :
    ∃ line rest v thost, headLines head = line :: rest ∧
      (∃ t, splitOnByte 32 line = [r.method, t, v] ∧ r.target = dropFragment t) ∧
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
content length 0 (and unless it is chunked there is no `Transfer-Encoding` either:
`parseRequest_no_transfer_encoding`; a chunked body is read by `chunkFeed`, `SpecChunked`). -/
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
      redirectCodes.contains c = true ∧ loc = redirectTarget v t) ∨
    (sv.ret = none ∧ l.ret = none ∧ c = 301 ∧
      loc = dirRedirect np req.query) := by
  intro l
  let P : Action → Prop := fun a => ∀ c loc, a = .redirect c loc →
    (∃ t, (sv.ret = some (c, some t) ∨ (sv.ret = none ∧ l.ret = some (c, some t))) ∧
      redirectCodes.contains c = true ∧ loc = redirectTarget v t) ∨
    (sv.ret = none ∧ l.ret = none ∧ c = 301 ∧
      loc = dirRedirect np req.query)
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

-- `bytes=first-last`, its conformance and the invalid-range vectors are in `SpecFeat.lean`
-- (`resolveRange_first_last_spec`, `resolveRange_conform`, `vector_range_invalid`): an invalid
-- range set is now answered 416, as nginx does (RFC 9110 §14.2 allows ignoring or rejecting it).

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

/-! ## 8. Variables and `return` (nginx `rewrite` module) -/

/-- **A template without `$` is used as written** (`return 301 /new;`). -/
theorem expand_plain (v : Vars) (t : Bytes) (h : 36 ∉ t) : expand v t = t :=
  expandAux_plain v _ t h

/-- **Every byte of an expansion comes from the template or from a variable's value.** Nothing
else (in particular nothing from the request that is not a variable's value) reaches a `return`
text or `Location`. -/
theorem expand_from (v : Vars) (t : Bytes) :
    ∀ c ∈ expand v t, c ∈ t ∨ ∃ n val, v.lookup n = some val ∧ c ∈ val :=
  expandAux_from v _ t

/-- **What `return` answers.** `return 444` closes the connection; `return code text` is a
redirect to `redirectTarget` of the text (expanded, made safe) for 301/302/303/307/308 and a response with the expanded text as
body otherwise; `return code` alone answers with that status (and its error page). -/
theorem retAction_spec (v : Vars) (c : Nat) (t : Option Bytes) :
    retAction v (c, t) =
      if c = 444 then .close else
      match t with
      | some t => if redirectCodes.contains c then .redirect c (redirectTarget v t) else .text c (expand v t)
      | none => .error c := by
  by_cases hc : c = 444
  · subst hc; simp [retAction]
  · simp only [hc, ↓reduceIte]
    cases t with
    | none => unfold retAction; split <;> simp_all
    | some t => unfold retAction; split <;> simp_all

theorem vector_expand_plain :
    expand default b!"/new/path?x=1" = b!"/new/path?x=1" ∧
    expand { (default : Vars) with uri := b!"/a", args := b!"q=1" } b!"https://h$uri$is_args$args" =
      b!"https://h/a?q=1" := by
  decide +kernel

/-! ## 9. Directories (nginx `index`, `autoindex`) -/

/-- **The whole directory rule.** For a directory request, the first `index` name (in order) that
is a safe segment and exists as a regular file is served, by an internal redirect to that file's
path; an absolute name (`/index.html`) reached in the list is, as in nginx, an internal redirect
to that path with the request's query (a 500 if it does not normalise, which `nginx -t`
refuses); if there is neither, the directory is listed when `autoindex` is on and forbidden (403)
when it is off; if the directory itself does not exist, 404. As in nginx, once a relative name
was missing the directory itself is checked: if it is not a directory, 404 (even when a later,
absolute name would redirect). -/
theorem serveDir_rule (eff : Settings) (np : NPath) (base : Bytes) (segs idxs : List Bytes)
    (o : Bytes → Option Kind) :
    (serveDir eff np base segs idxs).run o =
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
        | _ => .error 404 :=
  serveDir_run eff np base segs o idxs

/-! ## 10. MIME types (nginx `types`, `default_type`) -/

/-- **The type is the table's entry for the extension, or `default_type`.** The extension is that
of the last path segment, lower-cased; the table is `types` (or the built-in one when none is
configured). -/
theorem mimeFor_spec (types : List (Bytes × Bytes)) (dflt path : Bytes) :
    let table := if types.isEmpty then builtinTypes else types
    (table.lookup (extOf path) = none ∧ mimeFor types dflt path = dflt) ∨
      table.lookup (extOf path) = some (mimeFor types dflt path) := by
  unfold mimeFor
  simp only
  cases List.lookup (extOf path) (if types.isEmpty then builtinTypes else types) with
  | none => exact Or.inl ⟨rfl, rfl⟩
  | some m => exact Or.inr rfl

/-- The extension a type is looked up by is lower case (`A.HTML` is `html`). -/
theorem extOf_lowercase (path : Bytes) : lowerB (extOf path) = extOf path := extOf_lower path

theorem vector_mime :
    mimeFor [] b!"application/octet-stream" b!"/a/index.html" = b!"text/html" ∧
    mimeFor [] b!"application/octet-stream" b!"/a/INDEX.HTML" = b!"text/html" ∧
    mimeFor [] b!"application/octet-stream" b!"/a/x.tar.gz" = b!"application/gzip" ∧
    mimeFor [] b!"application/octet-stream" b!"/a.d/README" = b!"application/octet-stream" ∧
    mimeFor [] b!"application/octet-stream" b!"/a/x.unknown" = b!"application/octet-stream" ∧
    mimeFor [(b!"html", b!"text/x-mine")] b!"d" b!"/a.html" = b!"text/x-mine" ∧
    mimeFor [(b!"html", b!"text/x-mine")] b!"d" b!"/a.css" = b!"d" := by
  decide +kernel

/-! ## 11. File responses (RFC 9110 §8.8, §13, §14) -/

/-- **Every 200/206 file response describes the file.** It carries `Content-Type` (the MIME type
given), `Last-Modified` (the file's, or the response time if that is earlier) and the `ETag` the
answer was given; a multipart answer carries the last two, and the type in every part
(`multipartAnswer_spec`). -/
theorem fileResponse_content_headers (req : Request) (mime : Bytes) (size : Nat) (mtime now : Int)
    (tag : Bytes)
    (hs : (fileResponse req mime size mtime now tag).status = 200 ∨
      (fileResponse req mime size mtime now tag).status = 206) :
    ((fileResponse req mime size mtime now tag).parts = [] →
      (b!"Content-Type", mime) ∈ (fileResponse req mime size mtime now tag).headers) ∧
    (b!"Last-Modified", httpDate (lastModified mtime now)) ∈
      (fileResponse req mime size mtime now tag).headers ∧
    (b!"ETag", tag) ∈ (fileResponse req mime size mtime now tag).headers := by
  unfold fileResponse at *
  simp only at *
  have hm := fileAnswer_multi_bounds req size tag (lastModified mtime now) now
  revert hs hm
  generalize fileAnswer req size tag (lastModified mtime now) now = fa
  intro hs hm
  cases fa with
  | multi ps =>
    have := (hm ps rfl).2.1
    refine ⟨fun hp => ?_, by simp [rangeResponse]⟩
    simp only [rangeResponse] at hp
    subst hp; simp at this
  | _ => simp [rangeResponse] at hs ⊢

/-- **A 206 says which bytes it carries.** Its body is bytes `a` to `b` of the file
(`a ≤ b < size`) and its `Content-Range` is `bytes a-b/size`. -/
theorem fileResponse_partial (req : Request) (mime : Bytes) (size : Nat) (mtime now : Int)
    (tag : Bytes) (hs : (fileResponse req mime size mtime now tag).status = 206)
    (hp : (fileResponse req mime size mtime now tag).parts = []) :
    ∃ a b, a ≤ b ∧ b < size ∧ (fileResponse req mime size mtime now tag).body = some (a, b + 1 - a) ∧
      (b!"Content-Range", b!"bytes " ++ decDigits a ++ [45] ++ decDigits b ++ [47] ++ decDigits size) ∈
        (fileResponse req mime size mtime now tag).headers := by
  unfold fileResponse at *
  simp only at *
  have hb := fileAnswer_part_bounds req size tag (lastModified mtime now) now
  have hm := fileAnswer_multi_bounds req size tag (lastModified mtime now) now
  revert hs hp hb hm
  generalize fileAnswer req size tag (lastModified mtime now) now = fa
  intro hs hp hb hm
  cases fa with
  | part a b =>
    obtain ⟨h1, h2⟩ := hb a b rfl
    exact ⟨a, b, h1, h2, rfl, by simp [rangeResponse]⟩
  | multi ps =>
    have := (hm ps rfl).2.1
    simp only [rangeResponse] at hp
    subst hp; simp at this
  | _ => simp [rangeResponse] at hs

/-- **A multipart answer lists parts inside the file.** A file response with parts (RFC 9110
§14.6) is a 206 without a single body range, and its parts are at least two, each inside the file,
together no longer than the file or `maxMultipart`. -/
theorem fileResponse_multi (req : Request) (mime : Bytes) (size : Nat) (mtime now : Int)
    (tag : Bytes) (hp : (fileResponse req mime size mtime now tag).parts ≠ []) :
    (fileResponse req mime size mtime now tag).status = 206 ∧
    (fileResponse req mime size mtime now tag).body = none ∧
    (∀ p ∈ (fileResponse req mime size mtime now tag).parts, p.1 ≤ p.2 ∧ p.2 < size) ∧
    2 ≤ (fileResponse req mime size mtime now tag).parts.length ∧
    partsLen (fileResponse req mime size mtime now tag).parts ≤ size ∧
    partsLen (fileResponse req mime size mtime now tag).parts ≤ maxMultipart := by
  unfold fileResponse at *
  simp only at *
  have hb := fileAnswer_multi_bounds req size tag (lastModified mtime now) now
  revert hp hb
  generalize fileAnswer req size tag (lastModified mtime now) now = fa
  intro hp hb
  cases fa with
  | multi ps =>
    obtain ⟨h1, h2, h3, h4⟩ := hb ps rfl
    exact ⟨rfl, rfl, h1, h2, h3, h4⟩
  | _ => simp [rangeResponse] at hp

/-- **ETags are plain.** An `ETag` is `"`, lower-case hex digits and `-` only: nothing a client or
cache could misparse, and no file name in it. -/
theorem etag_chars (size : Nat) (mtime : Int) :
    ∀ c ∈ etag size mtime, c = 34 ∨ c = 45 ∨ isDigit c = true ∨ (97 ≤ c ∧ c ≤ 102) := by
  intro c hc
  unfold etag at hc
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with (((h | h) | h) | h) | h
  · exact Or.inl h
  · exact Or.inr (Or.inr (hexDigitsB_chars _ c h))
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (hexDigitsB_chars _ c h))
  · exact Or.inl h

/-- **HTTP dates are IMF-fixdate sized.** For every time from 1970 to the end of year 9999,
`httpDate` is 29 bytes ending in ` GMT` (RFC 9110 §5.6.7: `Sun, 06 Nov 1994 08:49:37 GMT`). -/
theorem httpDate_length (t : Int) (h0 : 0 ≤ t) (h1 : t < 253402300800) :
    (httpDate t).length = 29 ∧ ∃ p, httpDate t = p ++ b!" GMT" := by
  refine ⟨httpDate_length' t h0 h1, ?_⟩
  unfold httpDate
  exact ⟨_, rfl⟩

/-- The civil date of a day count up to 9999-12-31 has month 1–12, day 1–31 and year 1600–9999. -/
theorem civil_ranges (days : Nat) (h : days < 2932897) :
    1 ≤ (civil days).2.1 ∧ (civil days).2.1 ≤ 12 ∧ 1 ≤ (civil days).2.2 ∧ (civil days).2.2 ≤ 31 ∧
      1600 ≤ (civil days).1 ∧ (civil days).1 ≤ 9999 :=
  civil_bounds days h

theorem vector_http_date_end : httpDate 253402300799 = b!"Fri, 31 Dec 9999 23:59:59 GMT" := by
  decide +kernel

/-! ## 12. Listings (nginx `autoindex`) -/

/-- **Links decode back to the file name.** The link of a listed entry, percent-decoded, is the
entry's name. -/
theorem percentEncodeSeg_roundtrip (b : Bytes) : percentDecode (percentEncodeSeg b) = some b :=
  percentDecode_percentEncodeSeg b

/-- **A link cannot leave its attribute.** The `href` of a listed entry has no `"`, `&`, `<` or
`>` (`&` used to be left as is, which HTML reads as the start of a character reference). -/
theorem autoindexHref_attr_safe (e : Entry) :
    ∀ c ∈ autoindexHref e, c ≠ 34 ∧ c ≠ 38 ∧ c ≠ 60 ∧ c ≠ 62 :=
  autoindexHref_inert e

/-- **The listing page's markup is fixed.** The page is the fixed head with the HTML-escaped
`$uri` as title and heading, then one row per listed entry (an entry of the directory whose name
does not start with `.`), then the fixed tail. Each row is `<a href="LINK">NAME</a>` followed by
bytes without `"`, `&`, `<`, `>` (spaces, date, size, CRLF), where LINK is the entry's
`autoindexHref` (attribute-safe, `autoindexHref_attr_safe`) and NAME is HTML-escaped. So no file
name and no `$uri` can add markup to the page (CWE-79). -/
theorem autoindexPage_shape (uri : Bytes) (es : List Entry) :
    ∃ rows : List Bytes,
      autoindexPage uri es =
        b!"<html>\r\n<head><title>" ++ b!"Index of " ++ htmlEscape uri ++
          b!"</title></head>\r\n<body>\r\n<h1>" ++ b!"Index of " ++ htmlEscape uri ++
          b!"</h1><hr><pre><a href=\"../\">../</a>\r\n" ++ rows.flatten ++
          b!"</pre><hr></body>\r\n</html>\r\n" ∧
      ∀ row ∈ rows, ∃ e ∈ es, e.name.head? ≠ some 46 ∧ ∃ shown tail,
        row = b!"<a href=\"" ++ autoindexHref e ++ b!"\">" ++ htmlEscape shown ++ b!"</a>" ++ tail ∧
        ∀ c ∈ tail, c ≠ 34 ∧ c ≠ 38 ∧ c ≠ 60 ∧ c ≠ 62 := by
  refine ⟨_, autoindexPage_eq uri es, ?_⟩
  intro row hrow
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hrow
  have he' := List.mem_mergeSort.mp he
  obtain ⟨hes, hdot⟩ := List.mem_filter.mp he'
  refine ⟨e, hes, by simpa using hdot, autoindexRow_shape e⟩

theorem vector_autoindex_amp :
    autoindexHref ⟨b!"a&b", false, 0, 0⟩ = b!"a%26b" := by
  decide +kernel

/-! ## 13. Virtual hosts -/

/-- **A request without a host goes to the server with the empty name** (nginx: `server_name ""`,
which is also the default of a server without `server_name`): the first such server on the port,
else the `default_server`, else the first server. -/
theorem selectServer_no_host (servers : List Server) (port : Nat) :
    selectServer servers port none =
      ((serversOn servers port).find? (·.hasEmptyName) <|>
        (serversOn servers port).find? (·.listens.any fun l => l.port == port && l.default) <|>
        (serversOn servers port).head?) := rfl


/-- **Fallback server.** When no server on the port names the host (exactly or by wildcard), or
the request names none and no server on the port has the empty name, the `default_server` on
that port answers, else the first server on it. -/
theorem selectServer_fallback (servers : List Server) (port : Nat) (host : Option Bytes)
    (hno : ∀ h, host = some h →
      (∀ s ∈ serversOn servers port, h ∉ s.names) ∧ bestWildcard h (serversOn servers port) = none)
    (hnone : host = none → ∀ s ∈ serversOn servers port, s.hasEmptyName = false) :
    selectServer servers port host =
      ((serversOn servers port).find? (·.listens.any fun l => l.port == port && l.default) <|>
        (serversOn servers port).head?) := by
  unfold selectServer
  cases host with
  | none =>
    have hf : (serversOn servers port).find? (·.hasEmptyName) = none := by
      rw [List.find?_eq_none]
      intro s hs; simp [hnone rfl s hs]
    simp only [hf]; rfl
  | some h =>
    obtain ⟨hn, hw⟩ := hno h rfl
    have hf : (serversOn servers port).find? (fun x => decide (h ∈ x.names)) = none := by
      rw [List.find?_eq_none]
      intro s hs e
      exact hn s hs (by simpa using e)
    simp [hf, hw]

/-- **The longest wildcard wins.** The server `bestWildcard` picks has a matching wildcard name at
least as long as that of every other candidate. -/
theorem bestWildcard_longest (h : Bytes) (cands : List Server) (s : Server)
    (hb : bestWildcard h cands = some s) : ∀ s' ∈ cands, wildScore h s' ≤ wildScore h s :=
  bestWildcard_max' h cands s hb

/-! ## 14. Persistent connections (RFC 9112 §9.3) -/

/-- **Keep-alive, completely.** With the `Connection` tokens of the request (all fields, split at
`,`, trimmed, lower-cased): an HTTP/1.1 request keeps the connection open unless a token is
`close`; an HTTP/1.0 request keeps it open only if a token is `keep-alive`. -/
theorem keepAlive_iff (r : Request) :
    r.keepAlive = true ↔
      let toks := ((headerVals r.headers b!"connection").map lowerB).flatMap
        fun v => (splitOnByte 44 v).map trimWS
      (r.minor = 1 ∧ b!"close" ∉ toks) ∨ (r.minor ≠ 1 ∧ b!"keep-alive" ∈ toks) :=
  keepAlive_iff' r

/-! ## 15. Small parsers -/

/-- **`parseNat?` exactly.** It accepts 1 to 18 decimal digits and nothing else, and reads them
as the decimal number they spell. -/
theorem parseNat_some_iff (b : Bytes) (n : Nat) :
    parseNat? b = some n ↔ (b ≠ [] ∧ b.length ≤ 18 ∧ ∀ c ∈ b, isDigit c = true) ∧
      b.foldl (fun acc c => acc * 10 + (c.toNat - 48)) 0 = n :=
  parseNat_some_iff' b n

/-- Every number `parseNat?` accepts is below 10^18 (no `Content-Length` or range position of
unbounded size). -/
theorem parseNat_lt (b : Bytes) (n : Nat) (h : parseNat? b = some n) : n < 10 ^ 18 :=
  parseNat_lt' b n h

/-- A hex digit is worth less than 16, so `%XX` decodes to a single byte value below 256. -/
theorem hexVal_lt (c : UInt8) (v : Nat) (h : hexVal? c = some v) : v < 16 :=
  hexVal_lt' c v h

/-- **Hex digits are injective**: different numbers get different `hexDigitsB` strings. -/
theorem hexDigitsB_inj (a b : Nat) (h : hexDigitsB a = hexDigitsB b) : a = b :=
  hexDigitsB_inj' a b h

/-- **Different file versions get different ETags.** Equal ETags mean equal size and equal
modification time (as served, clamped at the epoch), so a 304 or an `If-Range` match is never
given for a file whose size or time changed. -/
theorem etag_injective (s s' : Nat) (m m' : Int) (h : etag s m = etag s' m') :
    s = s' ∧ m.toNat = m'.toNat :=
  etag_inj' s s' m m' h

/-- **`trimWS` removes exactly the surrounding blanks.** The result neither starts nor ends with
a space or tab, and the input is the result with only blanks before and after it. -/
theorem trimWS_spec (b : Bytes) :
    (∀ c, (trimWS b).head? = some c → isWS c = false) ∧
    (∀ c, (trimWS b).getLast? = some c → isWS c = false) ∧
    ∃ pre suf, b = pre ++ trimWS b ++ suf ∧ (∀ c ∈ pre, isWS c = true) ∧ (∀ c ∈ suf, isWS c = true) :=
  trimWS_spec' b

/-- **Request targets are bounded**: an accepted request's target is at most `maxTarget` (8192)
bytes (longer: 414). -/
theorem parseRequest_target_bound (head : Bytes) (r : Request) (h : parseRequest head = .ok r) :
    r.target.length ≤ maxTarget := by
  obtain ⟨_, _, _, _, _, _, _, _, ht, _⟩ := parseRequest_shape head r h
  exact parseTarget_len _ _ ht

/-- Which raw paths name a directory: a trailing `/`, `.` or `..` segment. -/
theorem vector_lastSegDir :
    lastSegDir b!"/a/" = true ∧ lastSegDir b!"/a/." = true ∧ lastSegDir b!"/a/.." = true ∧
    lastSegDir b!"/a" = false ∧ lastSegDir b!"/a/.b" = false ∧ lastSegDir b!"/" = true := by
  decide +kernel

theorem vector_small_parsers :
    parseNat? b!"007" = some 7 ∧ parseNat? b!"" = none ∧ parseNat? b!"1x" = none ∧
    parseNat? b!"999999999999999999" = some 999999999999999999 ∧
    parseNat? b!"1000000000000000000" = none ∧
    trimWS b!" \t a b \t" = b!"a b" ∧ hexDigitsB 255 = b!"ff" ∧ hexDigitsB 0 = b!"0" := by
  decide +kernel

end LeanNginx.Spec
