import LeanNginx.Proofs.Feat
import LeanNginx.Serve
import LeanNginx.SpecCore
import LeanNginx.SpecRouting
/-!
# Specs: closed functional gaps (requirements R48–R55)

* The proxy speaks HTTP/1.1 upstream; a body of unknown length is re-chunked for an HTTP/1.1
  client, and the last chunk is sent only when the upstream body really ended (R48).
* Old date formats, entity-tag lists with commas inside a tag (R49).
* Byte ranges: unit names without regard to case, whitespace around elements, invalid sets
  refused with 416 as nginx does, several ranges as `multipart/byteranges` (R50).
* Compatibility with nginx: fragments dropped, `return` text typed by the URI's extension, nginx's
  reason phrases and error pages (R51).
* `proxy_pass` with a URI part cannot be walked out of it (R53).
* `nginx -t` warns about every accepted directive without effect (R55).
-/

namespace LeanNginx.Spec
open LeanNginx LeanNginx.Proofs

/-! ## Byte ranges (RFC 9110 §14) -/

/-- **`bytes=first-last` as RFC 9110 §14.1.2 says.** A range whose last position is before its
first is invalid (§14.1.1); the set is then rejected with 416 (§14.2 allows ignoring or rejecting
it; nginx rejects it). A first position at or past the end is unsatisfiable (416); otherwise the
range is `first` to `last`, cut at the end of the file. -/
theorem resolveRange_first_last_spec (size : Nat) (a b : Bytes) (s e : Nat)
    (ha : parseNat? a = some s) (hb : parseNat? b = some e) :
    resolveRange size (b!"bytes=" ++ a ++ 45 :: b) =
      if e < s ∨ size ≤ s then .unsat else .part s (min e (size - 1)) := by
  unfold resolveRange
  rw [rangeSpecs_first_last a b s e ha hb]
  by_cases h1 : e < s
  · simp [h1]
  · by_cases h2 : size ≤ s
    · (simp [h1, h2, rangeOfParts, ByteSpec.sel]) <;> omega
    · have h3 : s < size := by omega
      have h4 : s ≤ e := by omega
      simp [h1, h2, h3, h4, rangeOfParts, ByteSpec.sel]

/-- Conformance: an in-file `first-last` range is served as asked, cut at the end of the file. -/
theorem resolveRange_conform (size : Nat) (a b : Bytes) (s e : Nat)
    (ha : parseNat? a = some s) (hb : parseNat? b = some e) (hs : s < size) (hse : s ≤ e) :
    resolveRange size (b!"bytes=" ++ a ++ 45 :: b) = .part s (min e (size - 1)) := by
  rw [resolveRange_first_last_spec size a b s e ha hb]
  have : ¬ (e < s ∨ size ≤ s) := by omega
  simp [this]

/-- **Range answers stay in the file.** One part lies in the file; a multipart answer has at least
two parts, each in the file, together not longer than the file (nginx's limit against
overlapping-range attacks, RFC 9110 §14.2) nor than `maxMultipart`. -/
theorem resolveRange_parts_spec (size : Nat) (spec : Bytes) :
    (∀ a b, resolveRange size spec = .part a b → a ≤ b ∧ b < size) ∧
    (∀ qs, resolveRange size spec = .multi qs →
      (∀ p ∈ qs, p.1 ≤ p.2 ∧ p.2 < size) ∧ 2 ≤ qs.length ∧ partsLen qs ≤ size ∧
        partsLen qs ≤ maxMultipart) :=
  resolveRange_parts size spec

/-- Vectors against nginx 1.30.9 (differential test): the unit without regard to case (§14.1),
spaces around elements (§5.6.1.2), invalid sets 416, several ranges multipart, overlapping ranges
longer than the file and an empty set ignored (whole file), another unit ignored (§14.2). -/
theorem vector_range_nginx :
    resolveRange 1000 b!"Bytes=0-1" = .part 0 1 ∧
    resolveRange 1000 b!"bytes= 0-1" = .part 0 1 ∧
    resolveRange 1000 b!"bytes=9-0" = .unsat ∧
    resolveRange 1000 b!"bytes=abc" = .unsat ∧
    resolveRange 1000 b!"bytes=0-99999999999999999999999" = .unsat ∧
    resolveRange 1000 b!"bytes=" = .full ∧
    resolveRange 1000 b!"bytes=0-1, 5-6" = .multi [(0, 1), (5, 6)] ∧
    resolveRange 1000 b!"bytes=0-999,0-999" = .full ∧
    resolveRange 1000 b!"bytes=0-1,2000-3000" = .part 0 1 ∧
    resolveRange 1000 b!"items=0-1" = .full := by
  decide +kernel

/-- `bytes=2000-1000` is invalid (416), as is past-the-end. -/
theorem vector_range_invalid :
    resolveRange 1000 b!"bytes=2000-1000" = .unsat ∧
    resolveRange 1000 b!"bytes=500-100" = .unsat ∧
    resolveRange 1000 b!"bytes=2000-3000" = .unsat ∧
    resolveRange 1000 b!"bytes=999-999" = .part 999 999 := by
  decide +kernel

/-! ## Multipart answers (RFC 9110 §14.6, §15.3.7.2; RFC 2046 §5.1.1) -/

/-- **A multipart answer is well formed.** When `multipartAnswer` builds one: every part read has
its range's length; the body is, for each part, CRLF, `--boundary`, CRLF and the encapsulated
part (`encapsulated`: its `Content-Type` and `Content-Range: bytes a-b/size` fields, an empty
line and its bytes), then CRLF,
`--boundary--`, CRLF (RFC 2046 §5.1.1); the boundary is nginx's (a counter as 20 digits) and
`--boundary` occurs in no part (RFC 2046: it must not appear inside an encapsulated part); the head
fields are `Content-Type: multipart/byteranges; boundary=…` and a `Content-Length` equal to the
body's length (and no `Content-Range`, §15.3.7.2). -/
theorem multipartAnswer_spec (seed : Nat) (mime : Bytes) (size : Nat) (ps : List (Nat × Nat))
    (datas : List Bytes) (k : Nat) (fs : List (Bytes × Bytes)) (body : Bytes)
    (h : multipartAnswer seed mime size ps datas = some (k, fs, body)) :
    datas.map List.length = ps.map (fun p => p.2 + 1 - p.1) ∧
    body = ((ps.zip datas).map fun x =>
        crlf ++ b!"--" ++ boundaryOf k ++ crlf ++ encapsulated mime size x.1 x.2).flatten ++
      crlf ++ b!"--" ++ boundaryOf k ++ b!"--" ++ crlf ∧
    (∀ x ∈ ps.zip datas, ¬ ∃ u w, encapsulated mime size x.1 x.2 = u ++ b!"--" ++ boundaryOf k ++ w) ∧
    fs = [(b!"Content-Type", b!"multipart/byteranges; boundary=" ++ boundaryOf k),
          (b!"Content-Length", decDigits body.length)] := by
  unfold multipartAnswer at h
  split at h
  · cases h
  · rename_i hl
    simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hl
    dsimp only at h
    split at h
    · cases h
    · rename_i k' hk
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      refine ⟨hl, ?_, ?_, rfl⟩
      · simp [multipartBody, List.flatMap, dashB, List.append_assoc, Function.comp_def]
      · intro x hx ⟨u, w, he⟩
        have hfree := pickBoundary_free _ _ _ _ hk (encapsulated mime size x.1 x.2)
          (List.mem_map.mpr ⟨x, hx, rfl⟩)
        rw [he] at hfree
        have := occursIn_append (dashB (boundaryOf k')) w u
        simp only [dashB, List.append_assoc] at this hfree
        rw [this] at hfree
        cases hfree

/-- The boundary is nginx's: the counter's decimal digits, zero-padded to 20. -/
theorem vector_boundary : boundaryOf 1 = b!"00000000000000000001" ∧
    boundaryOf 12345 = b!"00000000000000012345" := by decide +kernel

/-! ## The proxy's own version and re-chunked bodies (RFC 9112 §2.3, §7.1, §8) -/

/-- **The last chunk only after the whole body.** A relay re-chunking for the client sends the
last chunk (`0` CRLF CRLF) only in the step in which the upstream body became complete: when the
upstream closes a counted or chunked body early, the client gets no last chunk, so it can tell the
answer is incomplete (RFC 9112 §8; nginx closes the connection the same way). -/
theorem relay_lastChunk_complete (st : RelaySt) (d : ByteArray) :
    ((st.feedChunked d).1.complete = false →
      (st.feedChunked d).2 = chunkWire ((st.feed d).2.bytes d)) ∧
    ((st.eofChunked).2 ≠ [] → st.close.complete = true ∧ (st.eofChunked).2 = lastChunk) := by
  constructor
  · intro h
    simp only [RelaySt.feedChunked] at h ⊢
    simp [h]
  · intro h
    simp only [RelaySt.eofChunked] at h ⊢
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true] at hc
      exact ⟨hc.2, by simp [hc.1, hc.2]⟩
    · exact absurd rfl h

/-- A cut-short body: the upstream closes a counted or chunked body before its end; the relay is
`broken` (incomplete) and no last chunk is sent. A close-delimited body ends at the close. -/
theorem vector_relay_close :
    (RelaySt.counted 5).eofChunked = (.broken, []) ∧
    (RelaySt.chunks .start).eofChunked = (.broken, []) ∧
    RelaySt.toClose.eofChunked = (.finished, lastChunk) := by decide +kernel

/-- **Re-chunked data decodes back.** Pieces re-chunked by the relay, then the last chunk, are a
chunked body the strict decoder of R34 reads to exactly the pieces' bytes (a vector). -/
theorem vector_rechunk :
    chunkFeed 100 .start 0 (chunkWire b!"hello" ++ chunkWire [] ++ chunkWire b!", world" ++ lastChunk) =
      (.done 27, b!"hello, world") := by decide +kernel

/-- Only an HTTP/1.1 client gets a re-chunked body, never for HEAD, and only when the upstream's
length is unknown in advance (chunked or close-delimited). -/
theorem chunkOut_spec (minor : Nat) (head : Bool) (fr : UpFrame) :
    chunkOut minor head fr = true ↔ minor ≠ 0 ∧ head = false ∧ (fr = .chunked ∨ fr = .close) := by
  unfold chunkOut
  cases head <;> cases fr <;> simp

/-! ## Dates and entity tags (RFC 9110 §5.6.7, §8.8.3) -/

/-- **All three HTTP-date formats are read** (§5.6.7: a recipient MUST accept all three): the
example of the RFC in IMF-fixdate, RFC 850 and asctime form gives the same instant; an RFC 850
two-digit year 70–99 is 1970–1999 and 00–69 is 2000–2069. -/
theorem vector_date_formats :
    parseHttpDate b!"Sun, 06 Nov 1994 08:49:37 GMT" = some 784111777 ∧
    parseHttpDate b!"Sunday, 06-Nov-94 08:49:37 GMT" = some 784111777 ∧
    parseHttpDate b!"Sun Nov  6 08:49:37 1994" = some 784111777 ∧
    parseHttpDate b!"Thursday, 01-Jan-70 00:00:00 GMT" = some 0 ∧
    parseHttpDate b!"Saturday, 01-Jan-00 00:00:00 GMT" = some 946684800 := by
  decide +kernel

/-- **An RFC 850 year is never read as more than 50 years in the future** (§5.6.7) for any clock
from 2019 on: two-digit years map to 1970–2069. -/
theorem rfc850Year_bounds (yy : Nat) (h : yy < 100) : 1970 ≤ rfc850Year yy ∧ rfc850Year yy ≤ 2069 := by
  unfold rfc850Year; split <;> omega

/-- **Entity-tag lists split at commas outside tags** (§8.8.3: `etagc` allows `,` inside a
quoted tag): a tag with a comma is one element, weak tags keep their `W/`, blanks are dropped. -/
theorem vector_tag_list :
    tagList b!"\"a,b\", W/\"c\"" = [b!"\"a,b\"", b!"W/\"c\""] ∧
    tagList b!" \"x\" ,, *" = [b!"\"x\"", b!"*"] := by decide +kernel

/-! ## nginx compatibility (differential test against nginx 1.30.9) -/

/-- **Fragments are dropped** (RFC 3986 §3.5, as nginx does): `GET /a.txt#frag` asks for `/a.txt`. -/
theorem vector_fragment :
    (parseRequest b!"GET /a.txt#frag HTTP/1.1\r\nHost: x").toOption.map (·.path) = some b!"/a.txt" ∧
    (parseRequest b!"GET #x HTTP/1.1\r\nHost: x").toOption = none := by decide +kernel

theorem dropWhile_head_false (p : UInt8 → Bool) : ∀ (l : Bytes) (c : UInt8) (r : Bytes),
    l.dropWhile p = c :: r → p c = false
  | [], c, r, h => by simp at h
  | x :: l, c, r, h => by
    simp only [List.dropWhile_cons] at h
    split at h
    · exact dropWhile_head_false p l c r h
    · rename_i hx
      simp only [List.cons.injEq] at h
      obtain ⟨rfl, -⟩ := h
      simpa using hx

/-- The request's target is everything before its first `#`. -/
theorem dropFragment_spec (t : Bytes) : ∃ f, t = dropFragment t ++ f ∧ (35 : UInt8) ∉ dropFragment t ∧
    (f = [] ∨ f.head? = some 35) := by
  refine ⟨t.dropWhile (· != 35), (List.takeWhile_append_dropWhile).symm, ?_, ?_⟩
  · intro hm
    have := Proofs.takeWhile_all (· != 35) t 35 hm
    simp at this
  · cases h : t.dropWhile (· != 35) with
    | nil => exact Or.inl rfl
    | cons c r =>
      right
      have := dropWhile_head_false (· != 35) t c r h
      simp only [bne_eq_false_iff_eq] at this
      simp [this]

/-- **nginx's status lines and pages.** 302 is "Moved Temporarily" on the status line, its page
says "302 Found"; 401's page says "401 Authorization Required"; a status nginx has no page for
(418) has an empty body and no `Content-Type`; 412 and 416 have pages. -/
theorem vector_nginx_pages :
    statusLine 302 = b!"HTTP/1.1 302 Moved Temporarily\r\n" ∧
    pageReason 302 = b!"Found" ∧ pageReason 401 = b!"Authorization Required" ∧
    errorBody 418 true = ([], []) ∧ hasPage 412 = true ∧ hasPage 416 = true ∧
    hasPage 418 = false ∧ (errorBody 404 true).1 = b!"text/html" := by decide +kernel

/-- **A page-less answer says how long it is and no type.** Without a page the answer is its
head, `Content-Length: 0`, and no `Content-Type` (`ctypeField`). -/
theorem errorBody_nopage (code : Nat) (tokens : Bool) (h : hasPage code = false) :
    errorBody code tokens = ([], []) ∧ ctypeField [] = [] := by
  simp [errorBody, h, ctypeField]

/-! ## `proxy_pass` with a URI part (R53) -/

/-- **The upstream path stays under the `proxy_pass` URI part.** With `proxy_pass http://up/u…`,
every request forwarded upstream has a target `p` (then the query) that starts with the URI part
as configured (percent-encoded) and has no segment that some servers read as `.` or `..`
(`proxyAmbiguous`: `.`, `..`, `..;x`, a backslash), neither as sent nor once percent-decoded. So
`location /public { proxy_pass http://up/public/; }` with `GET /public../admin` is refused (400)
instead of reaching `/admin` upstream (nginx forwards `/public/../admin`). -/
theorem route_proxy_uri_confined (h : HttpConf) (sv : Server) (req : Request) (v : Vars)
    (np : NPath) (o : Bytes → Option Kind) (up : Upstream) (target u : Bytes)
    (hr : (route h sv req v np).run o = .proxy up target) (hu : up.uri = some u) :
    ∃ p rest, target = withQuery p req.query ∧ p = percentEncode u ++ rest ∧
      (∀ s ∈ splitOnByte 47 p, proxyAmbiguous s = false) ∧
      ∃ d, percentDecode p = some d ∧ ∀ s ∈ splitOnByte 47 d, proxyAmbiguous s = false := by
  unfold route at hr
  split at hr
  · exact absurd hr (by unfold retAction; split <;> (try split) <;> simp [Step.run])
  · simp only at hr
    split at hr
    · exact absurd hr (by unfold retAction; split <;> (try split) <;> simp [Step.run])
    · split at hr
      · simp [Step.run] at hr
      split at hr
      · simp [Step.run] at hr
      · simp only [Step.run, proxyTo_eq] at hr
        rcases hr with ⟨hc, hr⟩ | ⟨_, hr⟩
        · simp only [Action.proxy.injEq] at hr
          obtain ⟨rfl, rfl⟩ := hr
          simp only [hu, Option.isNone_some, Bool.false_or] at hc ⊢
          refine ⟨_, _, rfl, rfl, ?_⟩
          unfold proxyPathOk at hc
          simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hc
          obtain ⟨h1, h2⟩ := hc
          refine ⟨h1, ?_⟩
          split at h2
          · rename_i d hd
            exact ⟨d, hd, by simpa using h2⟩
          · cases h2
        · cases hr
    · split at hr
      · simp [Step.run] at hr
      · split at hr
        · exact absurd hr (Proofs.noProxy_run o _ (Proofs.tryFiles_noProxy _ _ _ _ _ _ _) up target)
        · exact absurd hr (Proofs.noProxy_run o _ (Proofs.serveStatic_noProxy _ _ _ _) up target)

/-- The off-by-slash case: the joined path has a `..` segment and is refused; a path that stays
under the URI part is forwarded. -/
theorem vector_proxy_off_by_slash :
    proxyPathOk (percentEncode b!"/public/" ++ percentEncodeStrict b!"../admin/secret") = false ∧
    proxyPathOk (percentEncode b!"/public/" ++ percentEncodeStrict b!"x/y") = true ∧
    proxyPathOk b!"/public/%2e%2e/admin" = false := by decide +kernel

/-! ## `nginx -t`: no silent knob that changes behaviour (R55) -/

/-- **Every accepted directive without effect is warned about.** If `nginx -t` accepts a
configuration, then for every directive of `ignoredDirectives` at main level, in `http`, in
every `server` and in every `location`, its warning is among the warnings printed. -/
theorem elabConfig_warns_ignored (ds : List Directive) (cfg : Config) (w : List String)
    (h : elabConfig ds = .ok (cfg, w)) :
    (∀ d ∈ ds, d.name ∈ ignoredDirectives → ignoredWarning d.name ∈ w) ∧
    (∀ hd ∈ ds, hd.name = b!"http" → ∀ hb, hd.block = some hb →
      (∀ c ∈ hb, c.name ∈ ignoredDirectives → ignoredWarning c.name ∈ w) ∧
      ∀ sd ∈ hb, sd.name = b!"server" → ∀ sb, sd.block = some sb →
        (∀ c ∈ sb, c.name ∈ ignoredDirectives → ignoredWarning c.name ∈ w) ∧
        ∀ ld ∈ sb, ld.name = b!"location" → ∀ lb, ld.block = some lb →
          ∀ c ∈ lb, c.name ∈ ignoredDirectives → ignoredWarning c.name ∈ w) := by
  rw [elabConfig_warnings ds cfg w h]
  have up : ∀ x, x ∈ configWarnings ds → x ∈ configWarnings ds ++ shadowWarnings cfg.http :=
    fun x hx => List.mem_append_left _ hx
  refine ⟨fun d hd hn => up _ (configWarnings_top ds d hd hn), ?_⟩
  intro hd hhd hn hb hhb
  have lh := configWarnings_block ds hd hb hhd hhb (Or.inl hn)
  refine ⟨fun c hc hcn => up _ (lh _ (configWarnings_top hb c hc hcn)), ?_⟩
  intro sd hsd hsn sb hsb
  have ls := configWarnings_block hb sd sb hsd hsb (Or.inr (Or.inl hsn))
  refine ⟨fun c hc hcn => up _ (lh _ (ls _ (configWarnings_top sb c hc hcn))), ?_⟩
  intro ld hld hln lb hlb c hc hcn
  have ll := configWarnings_block sb ld lb hld hlb (Or.inr (Or.inr hln))
  exact up _ (lh _ (ls _ (ll _ (configWarnings_top lb c hc hcn))))

/-- **The limits and TLS knobs leannginx does not enforce are warned about, not silent.** The
silent list holds only process-model and buffer knobs. -/
theorem vector_directive_classes :
    silentDirectives = [b!"pid", b!"sendfile", b!"tcp_nopush", b!"tcp_nodelay",
      b!"types_hash_max_size", b!"types_hash_bucket_size", b!"server_names_hash_bucket_size",
      b!"server_names_hash_max_size", b!"worker_rlimit_nofile", b!"client_body_buffer_size",
      b!"reset_timedout_connection", b!"open_file_cache", b!"ssl_buffer_size"] ∧
    (∀ n ∈ [b!"keepalive_requests", b!"client_header_timeout", b!"client_body_timeout",
        b!"send_timeout", b!"proxy_read_timeout", b!"proxy_connect_timeout", b!"proxy_send_timeout",
        b!"ssl_protocols", b!"ssl_ciphers", b!"ssl_prefer_server_ciphers", b!"ssl_session_tickets",
        b!"http2"], n ∈ ignoredDirectives) := by
  decide +kernel

end LeanNginx.Spec
