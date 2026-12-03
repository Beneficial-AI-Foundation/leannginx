import LeanNginx.SpecCore
import LeanNginx.SpecServe
import LeanNginx.Proofs.Cond
/-!
# leannginx specification: conditional requests, misdirected requests, small fixes

* HTTP dates in all three formats (RFC 9110 §5.6.7): every date the server writes reads back as
  its instant (`parseHttpDate_httpDate`), and the obsolete forms give the same instant (vectors).
* Preconditions (RFC 9110 §13): `fileAnswer`, the answer for a file, equals `rfcFileAnswer`, the
  evaluation order of §13.2.2 written out step by step (`fileAnswer_rfc`); in-memory answers
  (`return` texts, listings) have no validators and are evaluated accordingly (`condFinal`).
* A 304 carries the entity tag and `Vary` its 200 would carry (§15.4.5, `filePlan_304`).
* 421 Misdirected Request when the TLS name and the `Host` select different servers, or an
  `https://` target arrives without TLS (§7.4, `answerRequest_misdirected`).
* `Last-Modified` never later than the response time (§8.8.2.1), 205 without content (§15.3.6),
  `Range` only for GET (§14.2), 414 for a request line that is too long (RFC 9112 §3), and
  `https://` absolute-form targets (RFC 9112 §3.2.2).

nginx-tests: `not_modified.t`, `range.t`, `ssl_sni.t` (the 421 part).
-/
namespace LeanNginx.Spec
open LeanNginx LeanNginx.Proofs

/-! ## 1. HTTP dates (RFC 9110 §5.6.7) -/

/-- **Every date the server writes reads back as its instant**, for every time from 1970 to the
end of year 9999 (`httpDate` writes IMF-fixdate; `parseHttpDate` reads all three formats). -/
theorem parseHttpDate_httpDate (t : Int) (h0 : 0 ≤ t) (h1 : t < 253402300800) :
    parseHttpDate (httpDate t) = some t := by
  simp [parseHttpDate, parseImfDate_httpDate t h0 h1]

/-- **The three formats of one instant read the same** (RFC 9110 §5.6.7's example), the epoch in
two forms, a two-digit RFC 850 year below 70 is 20xx, leap days exist only in leap years, and
malformed dates are not dates (wrong day of month, lower-case `gmt`, hour 24, a single-digit day
in IMF-fixdate, an unknown month). -/
theorem vector_http_date_formats :
    parseHttpDate b!"Sun, 06 Nov 1994 08:49:37 GMT" = some 784111777 ∧
    parseHttpDate b!"Sunday, 06-Nov-94 08:49:37 GMT" = some 784111777 ∧
    parseHttpDate b!"Sun Nov  6 08:49:37 1994" = some 784111777 ∧
    parseHttpDate b!"Thu, 01 Jan 1970 00:00:00 GMT" = some 0 ∧
    parseHttpDate b!"Thursday, 01-Jan-70 00:00:00 GMT" = some 0 ∧
    parseHttpDate b!"Wednesday, 01-Jan-25 00:00:00 GMT" = some 1735689600 ∧
    parseHttpDate b!"Tue, 29 Feb 2000 00:00:00 GMT" = some 951782400 ∧
    parseHttpDate b!"Thu Feb 29 00:00:00 1900" = none ∧
    parseHttpDate b!"Sun, 31 Feb 2100 00:00:00 GMT" = none ∧
    parseHttpDate b!"Sun, 06 Nov 1994 08:49:37 gmt" = none ∧
    parseHttpDate b!"Sun, 06 Nov 1994 24:00:00 GMT" = none ∧
    parseHttpDate b!"Sun,  6 Nov 1994 08:49:37 GMT" = none ∧
    parseHttpDate b!"Sun, 06 Nob 1994 08:49:37 GMT" = none ∧
    parseHttpDate b!"\"6553f100-264\"" = none := by
  decide +kernel

/-- **RFC 850 two-digit years are never read more than 50 years ahead** (RFC 9110 §5.6.7): they
are 1970–2069, and 2069 is within 50 years of every year from 2019 on. -/
theorem rfc850Year_range (yy : Nat) (h : yy < 100) : 1970 ≤ rfc850Year yy ∧ rfc850Year yy ≤ 2069 := by
  unfold rfc850Year; split <;> omega

/-! ## 2. Preconditions, step by step (RFC 9110 §13.2.2) -/

/-- §13.2.2 steps 5 and 6. Step 5: a GET with `Range` and `If-Range` gets the range if `If-Range`
holds and the range applies to the file, otherwise the whole file. Step 6: otherwise the method is
performed: the range if one applies, else the whole file. -/
def rfcStep5 (req : Request) (size : Nat) (tag : Bytes) (lm : Int) : FileAnswer :=
  match rangeFor req size, header? req.headers b!"if-range" with
  | .part a b, some ir => if ifRangeHolds ir tag lm then .part a b else .whole
  | .part a b, none => .part a b
  | _, _ => .whole

/-- §13.2.2 step 4: for GET or HEAD without `If-None-Match`, a valid `If-Modified-Since` is
evaluated; it is false (the file was not modified after the date: `lm ≤ date`) → 304; otherwise
step 5. -/
def rfcStep4 (req : Request) (size : Nat) (tag : Bytes) (lm : Int) : FileAnswer :=
  if (req.method == b!"GET" || req.method == b!"HEAD") &&
      (header? req.headers b!"if-none-match").isNone then
    match (header? req.headers b!"if-modified-since").bind parseHttpDate with
    | some d => if lm ≤ d then .notModified else rfcStep5 req size tag lm
    | none => rfcStep5 req size tag lm
  else rfcStep5 req size tag lm

/-- §13.2.2 step 3: `If-None-Match` present: it is false when it is `*` or lists a tag weakly
matching the file's → 304 for GET and HEAD, 412 for other methods; true → step 5. Absent → step 4. -/
def rfcStep3 (req : Request) (size : Nat) (tag : Bytes) (lm : Int) : FileAnswer :=
  match header? req.headers b!"if-none-match" with
  | some v =>
    if etagMatches v tag then
      (if req.method == b!"GET" || req.method == b!"HEAD" then .notModified else .failed)
    else rfcStep5 req size tag lm
  | none => rfcStep4 req size tag lm

/-- **RFC 9110 §13.2.2, the order of evaluation, for a file.** First §13.2.1: the answer without
preconditions would be 416 (an unsatisfiable range on a GET), so the preconditions are ignored.
Step 1: `If-Match` present: true → step 3, false → 412. Step 2: no `If-Match`, a valid
`If-Unmodified-Since`: true (`lm ≤ date`) → step 3, false → 412. An invalid date is ignored
(§13.1.4). Then step 3. -/
def rfcFileAnswer (req : Request) (size : Nat) (tag : Bytes) (lm : Int) : FileAnswer :=
  if rangeFor req size = .unsat then .unsat else
  match header? req.headers b!"if-match" with
  | some v => if ifMatchHolds v (some tag) then rfcStep3 req size tag lm else .failed
  | none =>
    match (header? req.headers b!"if-unmodified-since").bind parseHttpDate with
    | some d => if lm ≤ d then rfcStep3 req size tag lm else .failed
    | none => rfcStep3 req size tag lm

theorem ite_cond_eq (c : Prop) [Decidable c] (a b x : Cond) :
    ((if c then a else b) = x) ↔ (c ∧ a = x ∨ ¬c ∧ b = x) := by
  by_cases hc : c <;> simp [hc]

theorem etagMatches_star (v tag : Bytes) :
    (etagMatches v tag || (tagList v).contains b!"*") = etagMatches v tag := by
  cases h : etagMatches v tag
  · simp only [Bool.false_or]
    unfold etagMatches at h
    rw [Bool.eq_false_iff] at h ⊢
    intro hc
    apply h
    rw [List.contains_iff_mem] at hc
    rw [List.any_eq_true]
    exact ⟨_, hc, by simp⟩
  · rfl

/-- **The server's answer for a file is the §13.2.2 algorithm**, for every request, file size,
entity tag and modification time. -/
theorem fileAnswer_rfc (req : Request) (size : Nat) (tag : Bytes) (lm : Int) :
    fileAnswer req size tag lm = rfcFileAnswer req size tag lm := by
  unfold fileAnswer rfcFileAnswer preconditions rfcStep3 rfcStep4 rfcStep5
  simp only [Option.any_some, etagMatches_star]
  generalize header? req.headers b!"if-match" = im
  generalize header? req.headers b!"if-none-match" = inm
  generalize (header? req.headers b!"if-unmodified-since").bind parseHttpDate = ius
  generalize (header? req.headers b!"if-modified-since").bind parseHttpDate = ims
  generalize header? req.headers b!"if-range" = ir
  generalize rangeFor req size = rr
  cases rr <;> cases im <;> cases inm <;> cases ius <;> cases ims <;> cases ir <;>
    simp [ite_cond_eq] <;> (repeat' split) <;> simp_all [ite_cond_eq] <;> omega

/-! ## 3. What a file answer says -/

/-- **The status of a file answer is `fileAnswer`'s.** -/
theorem fileResponse_status (req : Request) (mime : Bytes) (size : Nat) (mtime now : Int) (tag : Bytes) :
    (fileResponse req mime size mtime now tag).status =
      match fileAnswer req size tag (lastModified mtime now) with
      | .whole => 200 | .part _ _ => 206 | .unsat => 416 | .notModified => 304 | .failed => 412 := by
  unfold fileResponse
  simp only
  cases fileAnswer req size tag (lastModified mtime now) <;> rfl

theorem rfcStep5_ne (req : Request) (size : Nat) (tag : Bytes) (lm : Int) :
    rfcStep5 req size tag lm ≠ .notModified ∧ rfcStep5 req size tag lm ≠ .failed := by
  unfold rfcStep5
  constructor <;> (repeat' split) <;> simp

theorem rfcStep4_304 (req : Request) (size : Nat) (tag : Bytes) (lm : Int)
    (h : rfcStep4 req size tag lm = .notModified) :
    (req.method == b!"GET" || req.method == b!"HEAD") = true ∧
      header? req.headers b!"if-none-match" = none ∧
      ∃ d, (header? req.headers b!"if-modified-since").bind parseHttpDate = some d ∧ lm ≤ d := by
  have h5 := (rfcStep5_ne req size tag lm).1
  unfold rfcStep4 at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hc
    split at h
    · rename_i d hd
      split at h
      · exact ⟨hc.1, hc.2, d, hd, by assumption⟩
      · exact absurd h h5
    · exact absurd h h5
  · exact absurd h h5

theorem rfcStep3_304 (req : Request) (size : Nat) (tag : Bytes) (lm : Int)
    (h : rfcStep3 req size tag lm = .notModified) :
    (req.method == b!"GET" || req.method == b!"HEAD") = true ∧
      ((∃ inm, header? req.headers b!"if-none-match" = some inm ∧ etagMatches inm tag = true) ∨
       (header? req.headers b!"if-none-match" = none ∧
         ∃ d, (header? req.headers b!"if-modified-since").bind parseHttpDate = some d ∧ lm ≤ d)) := by
  have h5 := (rfcStep5_ne req size tag lm).1
  unfold rfcStep3 at h
  split at h
  · rename_i v hv
    split at h
    · split at h
      · exact ⟨by assumption, Or.inl ⟨v, hv, by assumption⟩⟩
      · cases h
    · exact absurd h h5
  · obtain ⟨a, b, c⟩ := rfcStep4_304 req size tag lm h
    exact ⟨a, Or.inr ⟨b, c⟩⟩

/-- **304 only when the client's copy is current** (R21): the method is GET or HEAD, and either
`If-None-Match` matches the entity tag (weak comparison, or `*`), or there is no `If-None-Match`
and the file was not modified after the valid `If-Modified-Since` date. -/
theorem fileAnswer_304 (req : Request) (size : Nat) (tag : Bytes) (lm : Int)
    (h : fileAnswer req size tag lm = .notModified) :
    (req.method = b!"GET" ∨ req.method = b!"HEAD") ∧
      ((∃ inm, header? req.headers b!"if-none-match" = some inm ∧ etagMatches inm tag = true) ∨
       (header? req.headers b!"if-none-match" = none ∧
         ∃ d, (header? req.headers b!"if-modified-since").bind parseHttpDate = some d ∧ lm ≤ d)) := by
  rw [fileAnswer_rfc] at h
  have h3 : rfcStep3 req size tag lm = .notModified := by
    unfold rfcFileAnswer at h
    split at h
    · cases h
    · split at h
      · split at h
        · exact h
        · cases h
      · split at h
        · split at h
          · exact h
          · cases h
        · exact h
  obtain ⟨hs, hr⟩ := rfcStep3_304 req size tag lm h3
  exact ⟨by simpa using hs, hr⟩

/-- **A weak comparison**: `If-None-Match` matches when a listed tag has the same opaque tag
(`W/` ignored on both sides), or is `*`. -/
theorem etagMatches_iff (inm tag : Bytes) :
    etagMatches inm tag = true ↔ ∃ t ∈ tagList inm, opaqueTag t = opaqueTag tag ∨ t = b!"*" := by
  simp [etagMatches, weakMatch]

/-- **If-Match uses the strong comparison**: it holds for `*`, or a listed tag equal to the
entity tag with neither weak (§13.1.1, §8.8.3.2). -/
theorem ifMatchHolds_iff (v tag : Bytes) :
    ifMatchHolds v (some tag) = true ↔
      ∃ t ∈ tagList v, t = b!"*" ∨ (t = tag ∧ weakTag t = false ∧ weakTag tag = false) := by
  simp only [ifMatchHolds, Option.any_some, List.any_eq_true, Bool.or_eq_true, beq_iff_eq,
    strongMatch, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true]
  constructor
  · rintro ⟨t, ht, h | ⟨⟨h1, h2⟩, h3⟩⟩
    · exact ⟨t, ht, Or.inl h⟩
    · exact ⟨t, ht, Or.inr ⟨by simpa using h3, h1, h2⟩⟩
  · rintro ⟨t, ht, h | ⟨h1, h2, h3⟩⟩
    · exact ⟨t, ht, Or.inl h⟩
    · exact ⟨t, ht, Or.inr ⟨⟨h2, h3⟩, by simpa using h1⟩⟩

/-- **A range only for GET** (RFC 9110 §14.2): for any other method (HEAD included) `Range` is
ignored, so the answer is never 206 or 416. -/
theorem rangeFor_get (req : Request) (size : Nat) (h : req.method ≠ b!"GET") :
    rangeFor req size = .full := by
  simp [rangeFor, h]

theorem fileAnswer_not_get (req : Request) (size : Nat) (tag : Bytes) (lm : Int)
    (h : req.method ≠ b!"GET") :
    (∀ a b, fileAnswer req size tag lm ≠ .part a b) ∧ fileAnswer req size tag lm ≠ .unsat := by
  refine ⟨fun a b hp => ?_, fun hu => ?_⟩
  · have := fileAnswer_part req size tag lm a b hp
    rw [rangeFor_get req size h] at this; cases this
  · unfold fileAnswer at hu
    rw [rangeFor_get req size h] at hu
    revert hu
    cases preconditions req.method req.headers (some tag) (some lm) <;> simp

/-- **Ranges only when asked, and only for this version.** A 206 answers a GET with a `Range`
whose part is what `Range` says, and either no `If-Range` or one that holds (strong comparison
with the entity tag, or exactly the `Last-Modified` time). -/
theorem fileAnswer_part_requires (req : Request) (size : Nat) (tag : Bytes) (lm : Int) (a b : Nat)
    (h : fileAnswer req size tag lm = .part a b) :
    req.method = b!"GET" ∧ (∃ r, header? req.headers b!"range" = some r ∧ resolveRange size r = .part a b) ∧
      (header? req.headers b!"if-range" = none ∨
        ∃ ir, header? req.headers b!"if-range" = some ir ∧ ifRangeHolds ir tag lm = true) := by
  have hr := fileAnswer_part req size tag lm a b h
  refine ⟨?_, ?_, ?_⟩
  · by_cases hm : req.method = b!"GET"
    · exact hm
    · rw [rangeFor_get req size hm] at hr; cases hr
  · unfold rangeFor at hr
    split at hr
    · split at hr
      · rename_i r hr'; exact ⟨r, hr', hr⟩
      · cases hr
    · cases hr
  · rw [fileAnswer_rfc] at h
    unfold rfcFileAnswer rfcStep3 rfcStep4 rfcStep5 at h
    cases hir : header? req.headers b!"if-range" with
    | none => exact Or.inl rfl
    | some ir =>
      refine Or.inr ⟨ir, rfl, ?_⟩
      rw [hir, hr] at h
      cases hh : ifRangeHolds ir tag lm
      · exfalso
        simp only [hh] at h
        repeat' split at h
        all_goals simp_all
      · rfl

/-- **`Last-Modified` is never later than the response** (RFC 9110 §8.8.2.1): every
`Last-Modified` a file answer carries is `lastModified mtime now`, which is at most `now`, and is
the file's own time when that is not in the future. -/
theorem fileResponse_lastModified (req : Request) (mime : Bytes) (size : Nat) (mtime now : Int)
    (tag v : Bytes) (h : (b!"Last-Modified", v) ∈ (fileResponse req mime size mtime now tag).headers) :
    v = httpDate (lastModified mtime now) := by
  unfold fileResponse at h
  simp only at h
  revert h
  cases fileAnswer req size tag (lastModified mtime now) <;> simp [rangeResponse] <;> decide

theorem lastModified_le (mtime now : Int) :
    lastModified mtime now ≤ now ∧ (mtime ≤ now → lastModified mtime now = mtime) := by
  unfold lastModified; omega

/-! ## 4. The 304 of a compressed file (RFC 9110 §15.4.5) -/

/-- **A 304 carries what its 200 would.** When a file plan answers 304, there is no body, and the
head carries `Last-Modified`, the entity tag `fileTag gz …`, the `Vary` fields `fileVary gz …`
and the `add_header` fields that the 200 carries (`gz`: the 200 would be compressed; then the tag is the weak
`W/…` one and `Vary: Accept-Encoding` is there with `gzip_vary on`, as in `filePlan_gzip`). -/
theorem filePlan_304 (types : List (Bytes × Bytes)) (req : Request) (path : Bytes) (size : Nat)
    (mtime now : Int) (eff : Settings) (hs : List (Bytes × Bytes)) (body : Option (Nat × Nat))
    (h : filePlan types req path size mtime now eff none = .plain 304 hs body) :
    ∃ mime, let gz := gzipApplies eff req mime size
      body = none ∧
      fileAnswer req size (fileTag gz size mtime) (lastModified mtime now) = .notModified ∧
      (b!"ETag", fileTag gz size mtime) ∈ hs ∧
      (b!"Last-Modified", httpDate (lastModified mtime now)) ∈ hs ∧
      (∀ f ∈ fileVary gz (eff.gzipVary.getD false), f ∈ hs) ∧
      ∀ f ∈ addFor (eff.addHeaders.getD []) 200, f ∈ hs := by
  obtain ⟨mime, hst, hhs, hb⟩ := filePlan_plain types req path size mtime now eff 304 hs body h
  refine ⟨mime, ?_⟩
  simp only at hst hhs hb ⊢
  have hs304 := hst.symm
  rw [fileResponse_status] at hs304
  generalize hfa : fileAnswer req size (fileTag (gzipApplies eff req mime size) size mtime)
    (lastModified mtime now) = fa at hs304
  cases fa <;> simp at hs304
  have hfr : fileResponse req mime size mtime now (fileTag (gzipApplies eff req mime size) size mtime) =
      { status := 304, body := none,
        headers := [(b!"Last-Modified", httpDate (lastModified mtime now)),
          (b!"ETag", fileTag (gzipApplies eff req mime size) size mtime)] } := by
    unfold fileResponse; simp only; rw [hfa]
  rw [hfr] at hhs hb
  simp only at hhs hb
  refine ⟨by simpa using hb, rfl, by simp [hhs], by simp [hhs], fun f hf => by simp [hhs, hf],
    fun f hf => ?_⟩
  have e : addFor (eff.addHeaders.getD []) 304 = addFor (eff.addHeaders.getD []) 200 := by
    simp [addFor, addHeaderCodes]
  rw [hhs, e]; simp [hf]

/-- A compressed 200's tag is the weak tag, an uncompressed one's the file's; only a compressed
answer has `Vary`. -/
theorem fileTag_fileVary (size : Nat) (mtime : Int) (vary : Bool) :
    fileTag true size mtime = weakEtag (etag size mtime) ∧ fileTag false size mtime = etag size mtime ∧
    fileVary false vary = [] ∧ (fileVary true vary = [(b!"Vary", b!"Accept-Encoding")] ↔ vary = true) := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  cases vary <;> simp [fileVary]

/-! ## 5. In-memory answers: `return` texts and listings -/

/-- **Preconditions on an answer without validators** (a `return` text, a listing): no entity tag
and no date, so `If-Unmodified-Since` and `If-Modified-Since` are ignored (§13.1.3, §13.1.4); an
`If-Match` without `*` fails (412); `If-None-Match: *` gives 304 for GET and HEAD (412
otherwise); anything else proceeds. -/
theorem preconditions_none (m : Bytes) (hs : List (Bytes × Bytes)) :
    preconditions m hs none none =
      if (match header? hs b!"if-match" with
          | some v => (tagList v).contains b!"*" | none => true) = false then .failed
      else if (match header? hs b!"if-none-match" with
          | some v => (tagList v).contains b!"*" | none => false) then
        (if m == b!"GET" || m == b!"HEAD" then .notModified else .failed)
      else .proceed := by
  have him : ∀ v, ifMatchHolds v none = (tagList v).contains b!"*" := by
    intro v
    unfold ifMatchHolds
    simp only [Option.any_none, Bool.or_false]
    cases h : (tagList v).contains b!"*"
    · rw [Bool.eq_false_iff] at h ⊢
      intro ha; apply h
      rw [List.any_eq_true] at ha
      obtain ⟨t, ht, e⟩ := ha
      simp only [beq_iff_eq] at e
      subst e
      exact List.contains_iff_mem.mpr ht
    · rw [List.any_eq_true]
      exact ⟨_, List.contains_iff_mem.mp h, by simp⟩
  unfold preconditions
  simp only [Option.any_none, Bool.false_or, him]
  generalize header? hs b!"if-match" = im
  generalize header? hs b!"if-none-match" = inm
  cases im <;> cases inm <;> simp <;> (repeat' split) <;> simp_all

/-- **`return` texts and listings answer preconditions** (`condFinal`): a 200 becomes 304 (same
extra headers, no content) or 412 (nginx's error page) exactly as `preconditions` says for an
answer without validators; every other answer is unchanged. -/
theorem condFinal_spec (h : HttpConf) (req : Request) :
    (∀ ct body ex, condFinal h req (.simple 200 ct body ex) =
      match preconditions req.method req.headers none none with
      | .proceed => .simple 200 ct body ex
      | .notModified => .simple 304 ct [] ex
      | .failed => errorFinal h 412 []) ∧
    (∀ dir uri ex, condFinal h req (.listing dir uri 200 ex) =
      match preconditions req.method req.headers none none with
      | .proceed => .listing dir uri 200 ex
      | .notModified => .simple 304 b!"text/html" [] ex
      | .failed => errorFinal h 412 []) ∧
    (∀ p size mtime eff err, condFinal h req (.file p size mtime eff err) = .file p size mtime eff err) ∧
    (∀ code ct body ex, code ≠ 200 → condFinal h req (.simple code ct body ex) = .simple code ct body ex) := by
  refine ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ _ => rfl, fun code ct body ex hc => ?_⟩
  unfold condFinal
  split
  all_goals first | rfl | simp_all

/-! ## 6. Misdirected requests (RFC 9110 §7.4) -/

theorem sstep_mapFinal_run (f : Final → Final) (o : Bytes → Option Kind) :
    ∀ p : SStep, (p.mapFinal f).run o = f (p.run o)
  | .done _ => rfl
  | .stat p k => by
    simp only [SStep.mapFinal, SStep.run]
    exact sstep_mapFinal_run f o (k (o p))

/-- **421 when the certificate's server is not the `Host`'s.** On a TLS connection, if the server
whose certificate was sent (the SNI name's, or the port's default without SNI) is not the server
the request's host selects, the answer is 421 Misdirected Request, whatever the file system says.
An `https://` target on a connection without TLS is 421 too. -/
theorem answerRequest_misdirected (h : HttpConf) (port : Nat) (tls : Bool) (sni : Option Bytes)
    (req : Request) (vars : Server → Vars) (users : Bytes → List (Bytes × Bytes))
    (hm : misdirected h.servers port tls sni req = true) (o : Bytes → Option Kind) :
    (answerRequest h port tls sni req vars users).run o = errorFinal h 421 [] := by
  simp [answerRequest, hm, SStep.run]

theorem misdirected_tls (servers : List Server) (port : Nat) (sni : Option Bytes) (host : Bytes)
    (req : Request) (hh : req.host = some host)
    (hd : (certServer servers port sni).map (·.idx) ≠ (selectServer servers port (some host)).map (·.idx)) :
    misdirected servers port true sni req = true := by
  simp [misdirected, hh, hd]

theorem misdirected_https_plain (servers : List Server) (port : Nat) (sni : Option Bytes) (req : Request)
    (ht : isPrefixB b!"https://" (lowerB req.target) = true) :
    misdirected servers port false sni req = true := by
  simp [misdirected, ht]

/-- The handshake's certificate and the 421 decision use the same server choice. -/
theorem certServer_sni (servers : List Server) (port : Nat) (s : Bytes) :
    certServer servers port (some s) = selectServer servers port (some (lowerB s)) := rfl

/-- **Plain HTTP is unaffected**: without TLS, and without an `https://` target, the answer is
`serveRequest`'s, with the preconditions of in-memory answers (`condFinal`). -/
theorem answerRequest_plain (h : HttpConf) (port : Nat) (sni : Option Bytes) (req : Request)
    (vars : Server → Vars) (users : Bytes → List (Bytes × Bytes))
    (ht : isPrefixB b!"https://" (lowerB req.target) = false) (o : Bytes → Option Kind) :
    (answerRequest h port false sni req vars users).run o =
      condFinal h req ((serveRequest h port req vars users).run o) := by
  have hm : misdirected h.servers port false sni req = false := by simp [misdirected, ht]
  simp only [answerRequest, hm]
  exact sstep_mapFinal_run _ o _

/-- **When the names agree, nothing changes**: over TLS, when the certificate's server is the
host's, the answer is `serveRequest`'s with `condFinal`, whatever the target's form. -/
theorem answerRequest_tls_same (h : HttpConf) (port : Nat) (sni : Option Bytes) (host : Bytes)
    (req : Request) (vars : Server → Vars) (users : Bytes → List (Bytes × Bytes))
    (hh : req.host = some host)
    (hs : (certServer h.servers port sni).map (·.idx) = (selectServer h.servers port (some host)).map (·.idx))
    (o : Bytes → Option Kind) :
    (answerRequest h port true sni req vars users).run o =
      condFinal h req ((serveRequest h port req vars users).run o) := by
  have hm : misdirected h.servers port true sni req = false := by simp [misdirected, hh, hs]
  simp only [answerRequest, hm]
  exact sstep_mapFinal_run _ o _

/-! ## 7. Small things -/

/-- **205 has no content** (RFC 9110 §15.3.6): `Content-Length: 0` and nothing after the head,
whatever text the configuration gave it. -/
theorem simpleWire_205 (head : Bool) (pre : List (Bytes × Bytes)) (ct body : Bytes)
    (post : List (Bytes × Bytes)) :
    simpleWire head 205 pre ct body post = renderHead 205 (pre ++ [(b!"Content-Length", b!"0")] ++ post) := by
  simp [simpleWire, bodyless]

theorem lineEnd_step (b : ByteArray) (i : Nat) :
    lineEnd b i = if i < b.size then (if b.get! i == 10 then i else lineEnd b (i + 1)) else b.size := by
  rw [lineEnd]

theorem lineEnd_spec (b : ByteArray) :
    ∀ i, (∀ j, i ≤ j → j < lineEnd b i → b.get! j ≠ 10) ∧ lineEnd b i ≤ max i b.size ∧
      (lineEnd b i < b.size → b.get! (lineEnd b i) = 10) ∧ (i ≤ b.size → i ≤ lineEnd b i) := by
  intro i
  induction i using lineEnd.induct (b := b) with
  | case1 i hi hl =>
    rw [lineEnd_step, if_pos hi, if_pos hl]
    refine ⟨fun j h1 h2 => absurd h2 (by omega), by omega, fun _ => by simpa using hl, fun _ => Nat.le_refl _⟩
  | case2 i hi hl ih =>
    rw [lineEnd_step, if_pos hi, if_neg hl]
    obtain ⟨h1, h2, h3, h4⟩ := ih
    refine ⟨fun j hj1 hj2 => ?_, by omega, h3, fun _ => by have := h4 (by omega); omega⟩
    rcases Nat.eq_or_lt_of_le hj1 with rfl | hj
    · simpa using hl
    · exact h1 j hj hj2
  | case3 i hi =>
    rw [lineEnd_step, if_neg hi]
    exact ⟨fun j h1 h2 => absurd h2 (by omega), by omega, fun h => absurd h (by omega), fun h => h⟩

/-- **414 when the request line is what is too long** (RFC 9112 §3): a head over `maxHead` is
answered 414 exactly when the request line (after the empty lines a client may send first) has no
line feed in its first `maxTarget + 1` bytes, all of which were received; otherwise 431 (the
header fields are too large). -/
theorem tooLargeCode_spec (buf : ByteArray) :
    (tooLargeCode buf = 414 ∨ tooLargeCode buf = 431) ∧
    (tooLargeCode buf = 414 ↔ ∀ j, skipNL buf 0 ≤ j → j ≤ skipNL buf 0 + maxTarget →
      j < buf.size ∧ buf.get! j ≠ 10) := by
  unfold tooLargeCode
  simp only
  generalize skipNL buf 0 = s
  obtain ⟨h1, h2, h3, h4⟩ := lineEnd_spec buf s
  refine ⟨by split <;> simp, ?_⟩
  constructor
  · intro h j hj1 hj2
    split at h
    · exact ⟨by omega, h1 j hj1 (by omega)⟩
    · cases h
  · intro h
    split
    · rfl
    · exfalso
      rename_i hn
      by_cases hs : s ≤ buf.size
      · have := h4 hs
        have ⟨hlt, hne⟩ := h (lineEnd buf s) this (by omega)
        exact hne (h3 hlt)
      · have := (h s (Nat.le_refl _) (by omega)).1; omega

/-- **Both absolute-form schemes are recognised** (RFC 9112 §3.2.2), in any letter case. -/
theorem absoluteRest_schemes (r : Bytes) :
    absoluteRest (b!"http://" ++ r) = some r ∧ absoluteRest (b!"https://" ++ r) = some r := by
  constructor
  · simp [absoluteRest, isPrefixB, lowerB, toLower, isUpper]
  · simp [absoluteRest, isPrefixB, lowerB, toLower, isUpper, List.isPrefixOf]

/-- **An absolute-form target is accepted** (RFC 9112 §3.2.2: a server MUST accept the
absolute-form): a target within the length limit, of target bytes, not starting with `/`, whose
scheme is `http://` or `https://` and whose authority is a valid host, parses, and its host is that
authority's (it overrides `Host`). -/
theorem parseTarget_absolute (t rest : Bytes) (hlen : t.length ≤ maxTarget)
    (hb : t.all targetByteOk = true) (hs : t.head? ≠ some 47) (hr : absoluteRest t = some rest)
    (ha : hostOk (splitFirst 47 rest).1 = true) :
    ∃ p q, parseTarget t = .ok (some (hostName (splitFirst 47 rest).1), p, q) := by
  unfold parseTarget
  rw [if_neg (by omega), if_neg (by simp [hb])]
  match t, hs with
  | [], _ => simp [absoluteRest, isPrefixB, lowerB, List.isPrefixOf] at hr
  | c :: cs, hs =>
    have hc : c ≠ 47 := fun e => hs (by simp [e])
    simp only
    split
    · rename_i h; simp at h; exact absurd h.1 hc
    · rw [hr]
      simp only
      rw [if_pos ha]
      exact ⟨_, _, rfl⟩

/-- `https://` absolute-form targets are accepted like `http://` ones (RFC 9112 §3.2.2), their
authority is the host (it overrides `Host`, §3.2.2), and `$request_uri` is the origin form. -/
theorem vector_https_absolute_form :
    (parseRequest b!"GET https://a.example/x?y HTTP/1.1\r\nHost: b.example").toOption.map
      (fun r => (r.host, r.path, r.originTarget)) = some (some b!"a.example", b!"/x", b!"/x?y") ∧
    (parseRequest b!"GET HTTPS://A.example:443 HTTP/1.1\r\nHost: b").toOption.map
      (fun r => (r.host, r.path)) = some (some b!"a.example", b!"/") ∧
    parseRequest b!"GET https://a..b/ HTTP/1.1\r\nHost: b" = .error 400 ∧
    parseRequest b!"GET ftp://a/ HTTP/1.1\r\nHost: b" = .error 400 := by
  decide +kernel

/-- Status lines of the new statuses. -/
theorem vector_new_reasons :
    statusLine 421 = b!"HTTP/1.1 421 Misdirected Request\r\n" ∧
    statusLine 205 = b!"HTTP/1.1 205 Reset Content\r\n" ∧
    statusLine 412 = b!"HTTP/1.1 412 Precondition Failed\r\n" := by
  decide +kernel

/-- Preconditions on a file, concretely (`etag 100 1000 = "3e8-64"`, modified at 1000 s). -/
theorem vector_preconditions :
    let r (m : Bytes) (hs : List (Bytes × Bytes)) : Request :=
      { method := m, target := b!"/f", path := b!"/f", query := none, minor := 1, headers := hs,
        host := some b!"a", contentLength := 0 }
    let tag := etag 100 1000
    -- If-Match: a different tag fails, the tag or `*` passes, a weak tag never matches strongly
    fileAnswer (r b!"GET" [(b!"if-match", b!"\"x\"")]) 100 tag 1000 = .failed ∧
    fileAnswer (r b!"GET" [(b!"if-match", b!"\"x\", \"3e8-64\"")]) 100 tag 1000 = .whole ∧
    fileAnswer (r b!"GET" [(b!"if-match", b!"*")]) 100 tag 1000 = .whole ∧
    fileAnswer (r b!"GET" [(b!"if-match", b!"W/\"3e8-64\"")]) 100 tag 1000 = .failed ∧
    -- If-Unmodified-Since: before the modification fails, at or after passes, garbage is ignored
    fileAnswer (r b!"GET" [(b!"if-unmodified-since", b!"Thu, 01 Jan 1970 00:00:00 GMT")]) 100 tag 1000 = .failed ∧
    fileAnswer (r b!"GET" [(b!"if-unmodified-since", b!"Thu, 01 Jan 1970 00:16:40 GMT")]) 100 tag 1000 = .whole ∧
    fileAnswer (r b!"GET" [(b!"if-unmodified-since", b!"yesterday")]) 100 tag 1000 = .whole ∧
    -- If-Match decides over If-Unmodified-Since
    fileAnswer (r b!"GET" [(b!"if-match", b!"*"),
      (b!"if-unmodified-since", b!"Thu, 01 Jan 1970 00:00:00 GMT")]) 100 tag 1000 = .whole ∧
    -- If-None-Match: weak comparison; 304 for GET/HEAD, 412 for POST
    fileAnswer (r b!"GET" [(b!"if-none-match", b!"W/\"3e8-64\"")]) 100 tag 1000 = .notModified ∧
    fileAnswer (r b!"HEAD" [(b!"if-none-match", b!"*")]) 100 tag 1000 = .notModified ∧
    fileAnswer (r b!"POST" [(b!"if-none-match", b!"*")]) 100 tag 1000 = .failed ∧
    -- If-Modified-Since in all three formats; ignored with If-None-Match
    fileAnswer (r b!"GET" [(b!"if-modified-since", b!"Thursday, 01-Jan-70 00:16:40 GMT")]) 100 tag 1000 = .notModified ∧
    fileAnswer (r b!"GET" [(b!"if-modified-since", b!"Thu Jan  1 00:16:40 1970")]) 100 tag 1000 = .notModified ∧
    fileAnswer (r b!"GET" [(b!"if-modified-since", b!"Thu, 01 Jan 1970 00:16:39 GMT")]) 100 tag 1000 = .whole ∧
    fileAnswer (r b!"GET" [(b!"if-none-match", b!"\"x\""),
      (b!"if-modified-since", b!"Thu, 01 Jan 1970 00:16:40 GMT")]) 100 tag 1000 = .whole ∧
    -- an unsatisfiable range is 416 even with a matching If-None-Match (§13.2.1)
    fileAnswer (r b!"GET" [(b!"if-none-match", b!"\"3e8-64\""), (b!"range", b!"bytes=500-")]) 100 tag 1000 = .unsat ∧
    -- a satisfiable range under a matching If-None-Match is 304; If-Range by tag and by date
    fileAnswer (r b!"GET" [(b!"if-none-match", b!"\"3e8-64\""), (b!"range", b!"bytes=0-9")]) 100 tag 1000 = .notModified ∧
    fileAnswer (r b!"GET" [(b!"range", b!"bytes=0-9"), (b!"if-range", b!"\"3e8-64\"")]) 100 tag 1000 = .part 0 9 ∧
    fileAnswer (r b!"GET" [(b!"range", b!"bytes=0-9"), (b!"if-range", b!"\"old\"")]) 100 tag 1000 = .whole ∧
    fileAnswer (r b!"GET" [(b!"range", b!"bytes=0-9"),
      (b!"if-range", b!"Thu, 01 Jan 1970 00:16:40 GMT")]) 100 tag 1000 = .part 0 9 ∧
    -- HEAD ignores Range
    fileAnswer (r b!"HEAD" [(b!"range", b!"bytes=0-9")]) 100 tag 1000 = .whole ∧
    fileAnswer (r b!"HEAD" [(b!"range", b!"bytes=500-")]) 100 tag 1000 = .whole := by
  decide +kernel

end LeanNginx.Spec
