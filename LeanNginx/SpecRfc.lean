import LeanNginx.SpecServe
import LeanNginx.SpecCore
/-!
# Specification of RFC 9110 / RFC 9112 requirements met by the pure layer (R40)

`docs/rfc-musts.csv` lists every MUST of RFC 9110 and RFC 9112. This file proves, for all inputs,
the ones whose behaviour is decided by pure functions (`parseRequest`, `parseTarget`,
`renderHead`, `filePlan`, `upstreamFields`, `clientFields`, `parseUpstreamHead`, `authChallenge`,
`frame`, `route`, `Request.keepAlive`, `acceptsGzip`). Rows that depend on what the IO shell
(`Main.lean`) does with these values (which fields it passes, when it closes) are not here; the
csv says so in their notes.

Sections follow the RFC sections. Same rules as `Spec.lean`: every theorem has a docstring,
statements are universal, and `./audit.sh` checks the axioms.
-/

set_option linter.unusedSimpArgs false

namespace LeanNginx.Spec
open LeanNginx LeanNginx.Proofs

/-! ## Helpers: lists, field names, byte classes -/

/-- A property of every byte follows from checking the 256 values (kernel-checked by `decide`). -/
theorem u8_forall_rfc {P : UInt8 → Prop} (h : ∀ n, n < 256 → P n.toUInt8) (x : UInt8) : P x := by
  have := h x.toNat x.toNat_lt
  simpa using this

/-- All 256 bytes: a blank is not a `tchar`. -/
theorem wsByte_nat : ∀ n, n < 256 → isWS n.toUInt8 = true → isTChar n.toUInt8 = false := by
  decide +kernel

/-- A blank (space or tab) is not a `tchar`. -/
theorem ws_not_tchar (c : UInt8) (h : isWS c = true) : isTChar c = false :=
  u8_forall_rfc (P := fun c => isWS c = true → isTChar c = false) wsByte_nat c h

/-- All 256 bytes: lower-casing keeps blanks blank. -/
theorem toLower_ws_nat : ∀ n, n < 256 → isWS (toLower n.toUInt8) = isWS n.toUInt8 := by
  decide +kernel

/-- Lower-casing keeps blanks blank and other bytes non-blank. -/
theorem isWS_toLower (c : UInt8) : isWS (toLower c) = isWS c :=
  u8_forall_rfc (P := fun c => isWS (toLower c) = isWS c) toLower_ws_nat c

/-- All 256 bytes: a field byte other than `"` and `\` is `qdtext`. -/
theorem qdtext_nat : ∀ n, n < 256 → fieldByteOk n.toUInt8 = true → n.toUInt8 ≠ 34 →
    n.toUInt8 ≠ 92 → qdtextB n.toUInt8 = true := by
  decide +kernel

/-- A field byte other than `"` and `\` is `qdtext`. -/
theorem qdtext_of_field (c : UInt8) (h : fieldByteOk c = true) (h1 : c ≠ 34) (h2 : c ≠ 92) :
    qdtextB c = true :=
  u8_forall_rfc (P := fun c => fieldByteOk c = true → c ≠ 34 → c ≠ 92 → qdtextB c = true) qdtext_nat c h h1 h2

/-- Splitting at a separator that occurs between `a` and `b` splits `a` and `b` separately. -/
theorem splitOnByte_append_sep_r (sep : UInt8) : ∀ (a b : Bytes),
    splitOnByte sep (a ++ sep :: b) = splitOnByte sep a ++ splitOnByte sep b
  | [], b => by simp [splitOnByte]
  | c :: a, b => by
    have ih := splitOnByte_append_sep_r sep a b
    by_cases hc : c = sep
    · subst hc; simp [splitOnByte, ih]
    · have hne : (c == sep) = false := by simpa using hc
      simp only [List.cons_append, splitOnByte, hne, Bool.false_eq_true, ite_false, ih]
      cases hs : splitOnByte sep a with
      | nil => cases a <;> simp [splitOnByte] at hs <;> split at hs <;> (try cases hs) <;> split at hs <;> cases hs
      | cons h t => simp

/-- A value without the separator is one element. -/
theorem splitOnByte_single_r (sep : UInt8) : ∀ (a : Bytes), sep ∉ a → splitOnByte sep a = [a]
  | [], _ => rfl
  | c :: a, h => by
    have hc : (c == sep) = false := by
      simp only [beq_eq_false_iff_ne]; intro e; subst e; exact h (by simp)
    have ih := splitOnByte_single_r sep a (fun h' => h (by simp [h']))
    simp [splitOnByte, hc, ih]

/-- A list value is read back as exactly its elements: splitting `e₁,e₂,…,eₙ` at the commas gives
`[e₁, e₂, …, eₙ]` when no element contains a comma. -/
theorem splitOnByte_joinWith (sep : UInt8) : ∀ (es : List Bytes), es ≠ [] → (∀ e ∈ es, sep ∉ e) →
    splitOnByte sep (joinWith [sep] es) = es
  | [], h, _ => absurd rfl h
  | [x], _, hs => by simp [joinWith, splitOnByte_single_r sep x (hs x (by simp))]
  | x :: y :: rest, _, hs => by
    have ih := splitOnByte_joinWith sep (y :: rest) (by simp) (fun e he => hs e (by simp_all))
    simp only [joinWith, List.append_assoc, List.singleton_append]
    rw [splitOnByte_append_sep_r, ih, splitOnByte_single_r sep x (hs x (by simp))]
    simp

/-- Lower-casing a list value lower-cases each element. -/
theorem lowerB_joinWith : ∀ (es : List Bytes), lowerB (joinWith [44] es) = joinWith [44] (es.map lowerB)
  | [] => rfl
  | [x] => rfl
  | x :: y :: rest => by
    have ih := lowerB_joinWith (y :: rest)
    simp only [joinWith, List.map_cons] at ih ⊢
    simp only [lowerB, List.map_append] at ih ⊢
    rw [ih]; rfl

/-- `trimWS` of a blank-only value is empty. -/
theorem trimWS_blank (b : Bytes) (h : ∀ c ∈ b, isWS c = true) : trimWS b = [] := by
  unfold trimWS
  have : b.dropWhile isWS = [] := by
    induction b with
    | nil => rfl
    | cons c t ih =>
      simp only [List.dropWhile_cons, h c (by simp), ite_true]
      exact ih (fun x hx => h x (by simp [hx]))
  simp [this]

/-- A value is blank (only spaces and tabs) exactly when trimming leaves nothing. -/
theorem trimWS_eq_nil_iff (b : Bytes) : trimWS b = [] ↔ ∀ c ∈ b, isWS c = true := by
  refine ⟨fun h => ?_, trimWS_blank b⟩
  obtain ⟨_, _, ⟨pre, suf, hb, hpre, hsuf⟩⟩ := trimWS_spec b
  rw [h] at hb
  intro c hc
  rw [hb] at hc
  simp only [List.append_nil, List.mem_append] at hc
  rcases hc with hc | hc
  · exact hpre c hc
  · exact hsuf c hc

/-- Lower-casing does not change whether an element is blank. -/
theorem trimWS_lowerB_nil (e : Bytes) : trimWS (lowerB e) = [] ↔ trimWS e = [] := by
  rw [trimWS_eq_nil_iff, trimWS_eq_nil_iff]
  simp [lowerB, isWS_toLower]

/-! ## RFC 9110 §4.2.1, §4.2.2, §7.1: request targets -/

/-- **The two request-target forms accepted** (RFC 9110 §4.2.1, §7.1; RFC 9112 §3.2). A target
that parses is either in origin form (it starts with `/`, and the `Host` field names the host),
or an `http://` URI whose authority is non-empty and has the shape of a host with an optional
port; the request's host is then that authority's. No other form (authority-form, `*`,
`https://`, another scheme, an empty host) is accepted. -/
theorem parseTarget_forms (t : Bytes) (th : Option Bytes) (p : Bytes) (q : Option Bytes)
    (h : parseTarget t = .ok (th, p, q)) :
    (t.head? = some 47 ∧ th = none) ∨
    (isPrefixB b!"http://" (lowerB t) = true ∧ (splitFirst 47 (t.drop 7)).1 ≠ [] ∧
      hostOk (splitFirst 47 (t.drop 7)).1 = true ∧
      th = some (hostName (splitFirst 47 (t.drop 7)).1)) := by
  unfold parseTarget at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · simp only [Except.ok.injEq, Prod.mk.injEq] at h
    exact Or.inl ⟨rfl, h.1.symm⟩
  · split at h
    · rename_i hpre
      rcases hs : splitFirst 47 (t.drop 7) with ⟨auth, path?⟩
      simp only [hs] at h
      split at h
      · rename_i hok
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        refine Or.inr ⟨hpre, ?_, hok, h.1.symm⟩
        intro he
        simp only at he
        rw [he] at hok
        simp [hostOk] at hok
      · cases h
    · cases h

/-- **`https` URIs are refused** (RFC 9110 §4.2.2: the server cannot process them as an `https`
origin here). No target that starts with `https://` (any case) parses. -/
theorem parseTarget_https_refused (t : Bytes) (h : isPrefixB b!"https://" (lowerB t) = true) :
    ∀ r, parseTarget t ≠ .ok r := by
  intro ⟨th, p, q⟩ hp
  rcases parseTarget_forms t th p q hp with ⟨h1, _⟩ | ⟨h2, _⟩
  · cases t with
    | nil => cases h1
    | cons c t =>
      simp only [List.head?_cons, Option.some.injEq] at h1
      subst h1
      simp [isPrefixB, lowerB, toLower, isUpper, List.isPrefixOf] at h
  · have hl := List.isPrefixOf_iff_prefix.mp h
    have hl2 := List.isPrefixOf_iff_prefix.mp h2
    obtain ⟨r1, e1⟩ := hl
    rw [← e1] at hl2
    simp [List.IsPrefix] at hl2

/-- **What an accepted request's target is** (RFC 9110 §4.2.1, §4.2.2, §7.1). For every
accepted request: its target starts with `/`, or it is an `http://` URI with a non-empty,
well-shaped authority that is the request's host; it is never an `https://` URI. -/
theorem parseRequest_target_forms (head : Bytes) (r : Request) (h : parseRequest head = .ok r) :
    (r.target.head? = some 47 ∨
      (isPrefixB b!"http://" (lowerB r.target) = true ∧ (splitFirst 47 (r.target.drop 7)).1 ≠ [] ∧
        hostOk (splitFirst 47 (r.target.drop 7)).1 = true ∧
        r.host = some (hostName (splitFirst 47 (r.target.drop 7)).1))) ∧
    isPrefixB b!"https://" (lowerB r.target) = false := by
  obtain ⟨_, _, _, thost, _, _, _, _, ht, _, _, _, _, hh, _⟩ := parseRequest_shape head r h
  refine ⟨?_, ?_⟩
  · rcases parseTarget_forms _ _ _ _ ht with ⟨h1, _⟩ | ⟨h1, h2, h3, h4⟩
    · exact Or.inl h1
    · refine Or.inr ⟨h1, h2, h3, ?_⟩
      subst h4
      unfold parseHost at hh
      split at hh
      · split at hh
        · cases hh
        · simp only [Except.ok.injEq] at hh; exact hh.symm
      · split at hh
        · cases hh
        · simp only [Except.ok.injEq] at hh; rw [← hh]; rfl
      · cases hh
  · cases hb : isPrefixB b!"https://" (lowerB r.target)
    · rfl
    · exact absurd ht (parseTarget_https_refused _ hb _)

/-! ## RFC 9110 §5.1, §5.3, §10.2.1, §11.6, §12.5.5: what the proxy forwards and relays -/

theorem ne_of_not_mem {x : Bytes} {l : List Bytes} (hx : x ∉ l) : ∀ y ∈ l, (y == x) = false := by
  intro y hy
  simp only [beq_eq_false_iff_ne]
  rintro rfl
  exact hx hy

/-- **Every other client field reaches the upstream, unchanged and in order** (RFC 9110 §5.1,
§5.3, §11.6.2, §13.2.1). For every field name `x` that is not hop-by-hop or set by the proxy
(`hopByHop`) and that the client does not list in `Connection`, the field lines named `x` in the
upstream request are exactly the client's, with the same values, in the same order. This covers
unrecognized fields, `Authorization` and the conditional fields. -/
theorem upstreamFields_forwarded (host m : Bytes) (hs : List (Bytes × Bytes)) (n : Nat) (x : Bytes)
    (hx1 : x ∉ hopByHop) (hx2 : x ∉ connTokens hs) :
    (upstreamFields host m hs n).filter (fun f => wireName f.1 == x) =
      hs.filter (fun f => wireName f.1 == x) := by
  have hne := ne_of_not_mem hx1
  have hH : wireName b!"Host" = b!"host" := by decide
  have hC : wireName b!"Connection" = b!"connection" := by decide
  have hL : wireName b!"Content-Length" = b!"content-length" := by decide
  have h1 := hne b!"host" (by decide)
  have h2 := hne b!"connection" (by decide)
  have h3 := hne b!"content-length" (by decide)
  have hf : (forwardable hs).filter (fun f => wireName f.1 == x) =
      hs.filter (fun f => wireName f.1 == x) := by
    unfold forwardable
    rw [List.filter_filter]
    apply List.filter_congr
    intro f _
    by_cases hfx : wireName f.1 = x
    · subst hfx
      have a1 : hopByHop.contains (wireName f.1) = false := by simpa using hx1
      have a2 : (connTokens hs).contains (wireName f.1) = false := by simpa using hx2
      simp [a1, a2, hx1, hx2]
    · simp [hfx]
  simp only [upstreamFields, List.filter_append, hf]
  split <;> simp [List.filter_cons, hH, hC, hL, h1, h2, h3]

/-- **Every other upstream field reaches the client, unchanged and in order** (RFC 9110 §5.3,
§10.2.1, §11.6.1). For every field name `x` the proxy neither hides (`hiddenUpstream`) nor finds
in the upstream's `Connection`, the field lines named `x` in the response to the client are the
upstream's, in order, followed by the location's `add_header` lines of that name (for the
statuses `add_header` applies to, R28: never a framing field). -/
theorem clientFields_relayed (tokens : Bool) (date : Bytes) (code : Nat) (hs : List (Bytes × Bytes))
    (fr : UpFrame) (adds : List (Bytes × Bytes)) (keep : Bool) (x : Bytes)
    (hx1 : x ∉ hiddenUpstream) (hx2 : x ∉ connTokens hs) :
    (clientFields (baseHeaders tokens date) code hs fr adds keep).filter
        (fun f => wireName f.1 == x) =
      hs.filter (fun f => wireName f.1 == x) ++ (addFor adds code).filter (fun f => wireName f.1 == x) := by
  have hne := ne_of_not_mem hx1
  have hS : wireName b!"Server" = b!"server" := by decide
  have hD : wireName b!"Date" = b!"date" := by decide
  have hC : wireName b!"Connection" = b!"connection" := by decide
  have hL : wireName b!"Content-Length" = b!"content-length" := by decide
  have h1 := hne b!"server" (by decide)
  have h2 := hne b!"date" (by decide)
  have h3 := hne b!"connection" (by decide)
  have h4 := hne b!"content-length" (by decide)
  have h5 := hne b!"transfer-encoding" (by decide)
  have hr : (relayable hs).filter (fun f => wireName f.1 == x) =
      hs.filter (fun f => wireName f.1 == x) := by
    unfold relayable
    rw [List.filter_filter]
    apply List.filter_congr
    intro f _
    by_cases hfx : wireName f.1 = x
    · subst hfx
      have a1 : hiddenUpstream.contains (wireName f.1) = false := by simpa using hx1
      have a2 : (connTokens hs).contains (wireName f.1) = false := by simpa using hx2
      simp [a1, a2, hx1, hx2]
    · simp [hfx]
  have ha : ((addFor adds code).filter notFraming).filter (fun f => wireName f.1 == x) =
      (addFor adds code).filter (fun f => wireName f.1 == x) := by
    rw [List.filter_filter]
    apply List.filter_congr
    intro f _
    by_cases hfx : wireName f.1 = x
    · subst hfx
      have e1 : (wireName f.1 != b!"content-length") = true := by
        simp only [bne_iff_ne, ne_eq]; intro e; rw [e] at h4; simp at h4
      have e2 : (wireName f.1 != b!"transfer-encoding") = true := by
        simp only [bne_iff_ne, ne_eq]; intro e; rw [e] at h5; simp at h5
      simp [notFraming, e1, e2]
    · simp [hfx]
  have hc : [connHeader keep].filter (fun f => wireName f.1 == x) = [] := by
    simp [connHeader, List.filter_cons, hC, h3]
  simp only [clientFields, baseHeaders, List.filter_append, hr, ha, hc, List.append_nil]
  have hb : [(b!"Server", serverName tokens), (b!"Date", date)].filter (fun f => wireName f.1 == x) = [] := by
    simp [List.filter_cons, hS, hD, h1, h2]
  rw [hb, List.nil_append]
  split <;> simp [List.filter_cons, hL, h4]

/-- **Where `add_header` does not apply, the proxy changes no relayed field** (RFC 9110 §10.2.1
`Allow`, §11.6.1 `WWW-Authenticate`): for a status outside `addHeaderCodes` (among them 401 and
405), the client gets exactly the upstream's lines of every relayed field name. -/
theorem clientFields_relayed_exact (tokens : Bool) (date : Bytes) (code : Nat)
    (hs : List (Bytes × Bytes)) (fr : UpFrame) (adds : List (Bytes × Bytes)) (keep : Bool) (x : Bytes)
    (hx1 : x ∉ hiddenUpstream) (hx2 : x ∉ connTokens hs) (hcode : code ∉ addHeaderCodes) :
    (clientFields (baseHeaders tokens date) code hs fr adds keep).filter
        (fun f => wireName f.1 == x) = hs.filter (fun f => wireName f.1 == x) := by
  rw [clientFields_relayed tokens date code hs fr adds keep x hx1 hx2]
  have : addFor adds code = [] := by
    simp only [addFor]
    have : addHeaderCodes.contains code = false := by simpa using hcode
    simp [this, hcode]
  simp [this]

/-- **The proxy's own `Date`** (RFC 9110 §6.6.1). The response to the client has exactly one
`Date` field, the proxy's (from its clock, via `baseHeaders`), whether or not the upstream sent
one, unless the location's `add_header` adds another. -/
theorem clientFields_date (tokens : Bool) (date : Bytes) (code : Nat) (hs : List (Bytes × Bytes))
    (fr : UpFrame) (adds : List (Bytes × Bytes)) (keep : Bool)
    (hadd : ∀ e ∈ adds, wireName e.1 ≠ b!"date") :
    (clientFields (baseHeaders tokens date) code hs fr adds keep).filter
        (fun f => wireName f.1 == b!"date") = [(b!"Date", date)] := by
  have hS : wireName b!"Server" = b!"server" := by decide
  have hD : wireName b!"Date" = b!"date" := by decide
  have hC : wireName b!"Connection" = b!"connection" := by decide
  have hL : wireName b!"Content-Length" = b!"content-length" := by decide
  have hr : (relayable hs).filter (fun f => wireName f.1 == b!"date") = [] := by
    rw [List.filter_eq_nil_iff]
    intro f hf heq
    have := (relayable_spec hs f hf).2.1
    simp only [beq_iff_eq] at heq
    rw [heq] at this
    exact this (by decide)
  have ha : ((addFor adds code).filter notFraming).filter (fun f => wireName f.1 == b!"date") = [] := by
    rw [List.filter_eq_nil_iff]
    intro f hf heq
    simp only [List.mem_filter, addFor] at hf
    split at hf
    · exact hadd f hf.1 (by simpa using heq)
    · simp at hf
  have hc : [connHeader keep].filter (fun f => wireName f.1 == b!"date") = [] := by
    simp [connHeader, List.filter_cons, hC]
  simp only [clientFields, baseHeaders, List.filter_append, hr, ha, hc, List.append_nil]
  split <;> simp [List.filter_cons, hS, hD, hL]

/-- **The proxy generates no `Vary`** (RFC 9110 §12.5.5: a proxy MUST NOT generate `*` in
`Vary`). The `Vary` lines of a proxied response are the upstream's, then the location's
`add_header` ones; the proxy adds none of its own. -/
theorem clientFields_vary (tokens : Bool) (date : Bytes) (code : Nat) (hs : List (Bytes × Bytes))
    (fr : UpFrame) (adds : List (Bytes × Bytes)) (keep : Bool) (hv : b!"vary" ∉ connTokens hs) :
    (clientFields (baseHeaders tokens date) code hs fr adds keep).filter
        (fun f => wireName f.1 == b!"vary") =
      hs.filter (fun f => wireName f.1 == b!"vary") ++
        (addFor adds code).filter (fun f => wireName f.1 == b!"vary") :=
  clientFields_relayed tokens date code hs fr adds keep _ (by decide) hv

/-- **`Connection: close` on every upstream request** (RFC 9112 §9.3: a client that does not
support persistent connections sends `close` in every request). The upstream request has exactly
one `Connection` field, `close`, whatever the client sent. -/
theorem upstreamFields_connection (host m : Bytes) (hs : List (Bytes × Bytes)) (n : Nat) :
    (upstreamFields host m hs n).filter (fun f => wireName f.1 == b!"connection") =
      [(b!"Connection", b!"close")] := by
  have hf : (forwardable hs).filter (fun f => wireName f.1 == b!"connection") = [] := by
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

/-! ## RFC 9110 §6.2, RFC 9112 §2.2, §4, RFC 9110 §5.6.3: the rendered head -/

/-- **The status line** (RFC 9110 §6.2, RFC 9112 §4). Every response head starts with
`HTTP/1.1`, a space, the status code, a space (also when the reason phrase is empty), the reason
phrase and CRLF; then one line per field and the empty line. -/
theorem renderHead_status_line (code : Nat) (hs : List (Bytes × Bytes)) :
    renderHead code hs =
      b!"HTTP/1.1 " ++ decDigits code ++ [32] ++ reason code ++ [13, 10] ++
        hs.flatMap renderField ++ [13, 10] := by
  simp [renderHead, statusLine, crlf]

/-- **The upstream request line says HTTP/1.0** (RFC 9110 §6.2: a client sends the version it
conforms to; the proxy frames its request by `Content-Length` only and sends `Connection: close`,
both HTTP/1.0 behaviour). -/
theorem upstreamHead_request_line (m t host : Bytes) (hs : List (Bytes × Bytes)) (n : Nat) :
    upstreamHead m t host hs n =
      m ++ [32] ++ t ++ b!" HTTP/1.0" ++ [13, 10] ++
        (upstreamFields host m hs n).flatMap renderField ++ [13, 10] := by
  simp [upstreamHead, upstreamLine, crlf]

/-- All 256 bytes: a `tchar` is not a blank. -/
theorem tchar_ws_nat : ∀ n, n < 256 → isTChar n.toUInt8 = true → isWS n.toUInt8 = false := by
  decide +kernel

/-- A `tchar` is not a blank. -/
theorem tchar_not_ws (c : UInt8) (h : isTChar c = true) : isWS c = false :=
  u8_forall_rfc (P := fun c => isTChar c = true → isWS c = false) tchar_ws_nat c h

/-- **A rendered field line has no whitespace before its colon** (RFC 9112 §5.1; RFC 9110 §5.6.3
BWS). It is the name's `tchar`s, `:`, one space, the value's field bytes and CRLF. -/
theorem renderField_shape (f : Bytes × Bytes) :
    renderField f = cleanName f.1 ++ [58, 32] ++ cleanValue f.2 ++ [13, 10] ∧
      ∀ c ∈ cleanName f.1, isTChar c = true ∧ isWS c = false := by
  refine ⟨by simp [renderField, crlf], fun c hc => ?_⟩
  simp only [cleanName, List.mem_filter] at hc
  exact ⟨hc.2, tchar_not_ws c hc.2⟩

/-- **No whitespace between the start line and the first field** (RFC 9112 §2.2). In every
response head, the byte after the status line is not a space or tab (it is the first field's
name, its colon, or the CR of the empty line). -/
theorem renderHead_no_ws_after_start (code : Nat) (hs : List (Bytes × Bytes)) :
    ∀ c, ((renderHead code hs).drop (statusLine code).length).head? = some c → isWS c = false := by
  intro c hc
  simp only [renderHead, List.append_assoc, List.drop_left] at hc
  cases hs with
  | nil => simp [crlf] at hc; subst hc; decide
  | cons f fs =>
    simp only [List.flatMap_cons, List.append_assoc, renderField] at hc
    cases hn : cleanName f.1 with
    | nil => simp [hn] at hc; subst hc; decide
    | cons d ds =>
      simp [hn] at hc
      subst hc
      exact ((renderField_shape f).2 d (by simp [hn])).2

/-- **No whitespace between the request line and the first field towards the upstream**
(RFC 9112 §2.2): the line after the upstream request line is `Host: …`. -/
theorem upstreamHead_host_first (m t host : Bytes) (hs : List (Bytes × Bytes)) (n : Nat) :
    ∃ rest, upstreamHead m t host hs n = upstreamLine m t ++ b!"Host: " ++ rest := by
  refine ⟨cleanValue host ++ [13, 10] ++ ((b!"Connection", b!"close") :: (
    (if n > 0 || needsLength m then [(b!"Content-Length", decDigits n)] else []) ++ forwardable hs)).flatMap renderField ++ crlf, ?_⟩
  have hn : cleanName b!"Host" = b!"Host" := by decide
  simp only [upstreamHead, upstreamFields, List.cons_append, List.nil_append, List.flatMap_cons,
    List.append_assoc, renderField, hn, crlf]

/-! ## RFC 9110 §5.4: field limits -/

/-- **A head larger than the server processes gets a 4xx** (RFC 9110 §5.4). The server never
waits for more of a head once it holds more than `maxHead` (32 KiB) bytes without a complete
one, every head it parses (accepted or refused) ends within the first `maxHead` bytes, and the
verdict for anything longer is 431 (Request Header Fields Too Large). This bounds every field
line, field value and the whole field section. -/
theorem frame_head_bounded (buf : ByteArray) (k mb : Nat) :
    (∀ s, frame buf k mb = .needHead s → buf.size ≤ maxHead) ∧
    (∀ req hs he bs be, frame buf k mb = .ready req hs he bs be → he ≤ maxHead) ∧
    (∀ code hs he, frame buf k mb = .bad code hs he → he ≤ maxHead) ∧
    Frame.tooLarge.rejectCode = some 431 := by
  refine ⟨?_, ?_, ?_, rfl⟩
  · intro s h
    unfold frame at h; dsimp only at h
    split at h
    · split at h
      · cases h
      · omega
    · split at h
      · cases h
      · split at h
        · cases h
        · split at h
          · cases h
          · split at h <;> cases h
  · intro req hs he bs be h
    unfold frame at h; dsimp only at h
    split at h
    · split at h <;> cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · split at h
          · cases h
          · split at h
            · cases h
            · cases h; omega
  · intro code hs he h
    unfold frame at h; dsimp only at h
    split at h
    · split at h <;> cases h
    · split at h
      · cases h
      · split at h
        · cases h; omega
        · split at h
          · cases h
          · split at h <;> cases h

/-! ## RFC 9110 §5.5: field values are trimmed -/

theorem parseField_trimmed (l : Bytes) (f : Bytes × Bytes) (h : parseField l = some f) :
    (∀ c, f.2.head? = some c → isWS c = false) ∧ (∀ c, f.2.getLast? = some c → isWS c = false) := by
  unfold parseField at h
  split at h
  · cases h
  · rename_i v _
    dsimp only at h
    split at h
    · simp only [Option.some.injEq] at h
      subst h
      exact ⟨(trimWS_spec v).1, (trimWS_spec v).2.1⟩
    · cases h

/-- Every value `parseFields` produces is trimmed. -/
theorem parseFields_trimmed : ∀ (ls : List Bytes) (fs : List (Bytes × Bytes)), parseFields ls = some fs →
    ∀ f ∈ fs, (∀ c, f.2.head? = some c → isWS c = false) ∧ (∀ c, f.2.getLast? = some c → isWS c = false)
  | [], fs, h => by simp [parseFields] at h; subst h; simp
  | l :: ls, fs, h => by
    simp only [parseFields, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨f, hf, fs', hfs, rfl⟩ := h
    intro g hg
    cases List.mem_cons.mp hg with
    | inl e => subst e; exact parseField_trimmed l _ hf
    | inr e => exact parseFields_trimmed ls fs' hfs g e

/-- **Field values are stored without surrounding whitespace** (RFC 9110 §5.5: a field parser
excludes leading and trailing whitespace before evaluating the value). In every accepted request,
no field value starts or ends with a space or tab. -/
theorem parseRequest_values_trimmed (head : Bytes) (r : Request) (h : parseRequest head = .ok r) :
    ∀ f ∈ r.headers,
      (∀ c, f.2.head? = some c → isWS c = false) ∧ (∀ c, f.2.getLast? = some c → isWS c = false) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, hf, _⟩ := parseRequest_shape head r h
  exact parseFields_trimmed _ _ hf

/-- **The same for the upstream's response fields** (RFC 9110 §5.5): no value of a parsed upstream
head starts or ends with a space or tab. -/
theorem parseUpstreamHead_values_trimmed (head : Bytes) (code : Nat) (hs : List (Bytes × Bytes))
    (h : parseUpstreamHead head = some (code, hs)) :
    ∀ f ∈ hs,
      (∀ c, f.2.head? = some c → isWS c = false) ∧ (∀ c, f.2.getLast? = some c → isWS c = false) := by
  unfold parseUpstreamHead at h
  split at h
  · cases h
  split at h
  · split at h
    · dsimp only at h
      split at h
      · split at h
        · simp only [Option.map_eq_some_iff] at h
          obtain ⟨fs, hfs, he⟩ := h
          cases he
          exact parseFields_trimmed _ _ hfs
        · cases h
      · cases h
    · cases h
  · cases h

/-! ## RFC 9110 §5.6.1: lists -/

/-- **The list-valued fields the server generates have no empty elements** (RFC 9110
§5.6.1.1): `Allow` (on 405) is `GET, HEAD`, `Vary` (gzip answers) is `Accept-Encoding`, and
`Connection` is `keep-alive` or `close`; every element of each, split at commas and trimmed, is
non-empty. (`add_header` values are the operator's text and are not covered.) -/
theorem generated_lists_no_empty :
    (∀ code, ∀ f ∈ allowFor code, f.2 = b!"GET, HEAD") ∧
    (∀ eff code, ∀ f ∈ errorExtraHeaders eff code, f.1 = b!"Allow" → f.2 = b!"GET, HEAD") ∧
    (∀ mime size mtime z vary, ∀ f ∈ gzipHeaders mime size mtime z vary,
      f.1 = b!"Vary" → f.2 = b!"Accept-Encoding") ∧
    (∀ keep, (connHeader keep).2 = b!"keep-alive" ∨ (connHeader keep).2 = b!"close") ∧
    (∀ v ∈ [b!"GET, HEAD", b!"Accept-Encoding", b!"keep-alive", b!"close"],
      ∀ e ∈ splitOnByte 44 v, trimWS e ≠ []) := by
  refine ⟨?_, ?_, ?_, ?_, by decide⟩
  · intro code f hf
    simp only [allowFor] at hf
    split at hf
    · simp at hf; subst hf; rfl
    · simp at hf
  · intro eff code f hf hn
    simp only [errorExtraHeaders, List.mem_append] at hf
    rcases hf with hf | hf
    · split at hf
      · simp only [authChallenge] at hf
        split at hf
        · simp at hf; subst hf; simp at hn
        · simp at hf
      · simp at hf
    · split at hf
      · simp at hf; subst hf; rfl
      · simp at hf
  · intro mime size mtime z vary f hf hn
    simp only [gzipHeaders, List.mem_append] at hf
    rcases hf with hf | hf
    · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl <;> simp at hn
    · split at hf
      · simp at hf; subst hf; rfl
      · simp at hf
  · intro keep; cases keep <;> simp [connHeader]

/-- All 256 bytes: only a comma lower-cases to a comma. -/
theorem toLower_comma_nat : ∀ n, n < 256 → (toLower n.toUInt8 = 44) = (n.toUInt8 = 44) := by
  decide +kernel

/-- Lower-casing neither creates nor removes commas. -/
theorem toLower_eq_comma (c : UInt8) : (toLower c = 44) = (c = 44) :=
  u8_forall_rfc (P := fun c => (toLower c = 44) = (c = 44)) toLower_comma_nat c

/-- How a list value is read: its elements, lower-cased, each tested after trimming. A blank
element (spaces and tabs only, or nothing) never passes a test that the empty string fails, so
it counts as if it were not there. -/
theorem list_any_nonblank (P : Bytes → Bool) (hP : P [] = false) (es : List Bytes)
    (hne : es ≠ []) (hc : ∀ e ∈ es, 44 ∉ e) :
    (splitOnByte 44 (lowerB (joinWith [44] es))).any (fun e => P (trimWS e)) =
      (es.filter (fun e => trimWS e != [])).any (fun e => P (trimWS (lowerB e))) := by
  have hc' : ∀ e ∈ es.map lowerB, (44 : UInt8) ∉ e := by
    intro e he
    simp only [List.mem_map] at he
    obtain ⟨e0, he0, rfl⟩ := he
    intro hm
    simp only [lowerB, List.mem_map] at hm
    obtain ⟨c, hc0, hcl⟩ := hm
    rw [toLower_eq_comma] at hcl
    subst hcl
    exact hc e0 he0 hc0
  rw [lowerB_joinWith, splitOnByte_joinWith 44 _ (by simpa using hne) hc', List.any_map,
    List.any_filter]
  congr 1
  funext e
  by_cases hb : trimWS e = []
  · have : trimWS (lowerB e) = [] := (trimWS_lowerB_nil e).mpr hb
    simp [hb, this, hP]
  · simp [hb]

/-- The values of the fields named `name` when one field in the middle is `(n, v)`. -/
theorem headerVals_mid (pre post : List (Bytes × Bytes)) (n v name : Bytes) :
    headerVals (pre ++ (n, v) :: post) name =
      headerVals pre name ++ (if n == name then [v] else []) ++ headerVals post name := by
  by_cases hn : n = name <;> simp [headerVals, List.filterMap_append, List.filterMap_cons, hn]

/-- **Empty list elements are ignored in `Connection`** (RFC 9110 §5.6.1.2: a recipient parses
and ignores empty list elements; it accepts `#element` lists with OWS around the commas). Take
any field whose value is a list `e₁,…,eₙ` (no element contains a comma). Replacing it by any other
list with the same non-blank elements in the same order (adding or removing empty or blank
elements anywhere) does not change whether the connection is kept alive. -/
theorem keepAlive_ignores_empty (r : Request) (pre post : List (Bytes × Bytes)) (n : Bytes)
    (es es' : List Bytes) (hne : es ≠ []) (hne' : es' ≠ []) (hc : ∀ e ∈ es ++ es', 44 ∉ e)
    (hsame : es.filter (fun e => trimWS e != []) = es'.filter (fun e => trimWS e != [])) :
    { r with headers := pre ++ (n, joinWith [44] es) :: post }.keepAlive =
      { r with headers := pre ++ (n, joinWith [44] es') :: post }.keepAlive := by
  have key : ∀ tok : Bytes, tok ≠ [] →
      (splitOnByte 44 (lowerB (joinWith [44] es))).any (fun e => trimWS e == tok) =
        (splitOnByte 44 (lowerB (joinWith [44] es'))).any (fun e => trimWS e == tok) := by
    intro tok ht
    have hP : ([] == tok) = false := by
      cases tok with
      | nil => exact absurd rfl ht
      | cons _ _ => rfl
    rw [list_any_nonblank (· == tok) hP es hne (fun e he => hc e (by simp [he])),
      list_any_nonblank (· == tok) hP es' hne' (fun e he => hc e (by simp [he])), hsame]
  have k1 := key b!"close" (List.cons_ne_nil _ _)
  have k2 := key b!"keep-alive" (List.cons_ne_nil _ _)
  simp only [Request.keepAlive, headerVals_mid, List.map_append, List.any_append]
  by_cases hn : n = b!"connection" <;> simp [hn, Function.comp_def, k1, k2]

/-- **A list is read as its elements with the whitespace around commas removed** (RFC 9110
§5.6.1.2, the `#element` rule `[ element ] *( OWS "," OWS [ element ] )`). Splitting a list
value at its commas and trimming gives exactly the elements, each without its surrounding OWS. -/
theorem list_elements_read (es : List Bytes) (hne : es ≠ []) (hc : ∀ e ∈ es, 44 ∉ e) :
    (splitOnByte 44 (joinWith [44] es)).map trimWS = es.map trimWS := by
  rw [splitOnByte_joinWith 44 es hne hc]

/-- `aeItems` of a blank element: no coding, no parameters. -/
theorem aeItem_blank (e : Bytes) (hb : trimWS e = []) :
    (match (splitOnByte 59 e).map (fun p => lowerB (trimWS p)) with
      | coding :: params => some (coding, params)
      | [] => none) = some (([] : Bytes), ([] : List Bytes)) := by
  have hw := (trimWS_eq_nil_iff e).mp hb
  have h59 : (59 : UInt8) ∉ e := by
    intro hm; have := hw 59 hm; simp [isWS] at this
  rw [splitOnByte_single_r 59 e h59]
  simp [hb, lowerB]

/-- Blank items, which read as no coding, never decide an `any` test that the empty item fails. -/
theorem filterMap_any_nonblank (F : Bytes → Option (Bytes × List Bytes))
    (hF : ∀ e, trimWS e = [] → F e = some ([], [])) (p : Bytes × List Bytes → Bool)
    (hp : p ([], []) = false) : ∀ es : List Bytes,
    (es.filterMap F).any p = ((es.filter (fun e => trimWS e != [])).filterMap F).any p
  | [] => rfl
  | e :: es => by
    have ih := filterMap_any_nonblank F hF p hp es
    by_cases hb : trimWS e = []
    · simp [List.filterMap_cons, hF e hb, hb, hp, ih]
    · have : (trimWS e != []) = true := by simpa using hb
      simp only [List.filter_cons, this, ite_true, List.filterMap_cons]
      cases F e <;> simp [ih]

/-- Blank items, which read as no coding, never decide an `all` test that the empty item passes. -/
theorem filterMap_all_nonblank (F : Bytes → Option (Bytes × List Bytes))
    (hF : ∀ e, trimWS e = [] → F e = some ([], [])) (p : Bytes × List Bytes → Bool)
    (hp : p ([], []) = true) : ∀ es : List Bytes,
    (es.filterMap F).all p = ((es.filter (fun e => trimWS e != [])).filterMap F).all p
  | [] => rfl
  | e :: es => by
    have ih := filterMap_all_nonblank F hF p hp es
    by_cases hb : trimWS e = []
    · simp [List.filterMap_cons, hF e hb, hb, hp, ih]
    · have : (trimWS e != []) = true := by simpa using hb
      simp only [List.filter_cons, this, ite_true, List.filterMap_cons]
      cases F e <;> simp [ih]

/-- One `Accept-Encoding` item as `aeItems` reads it: its coding and parameters. -/
def aeItemOf (item : Bytes) : Option (Bytes × List Bytes) :=
  match (splitOnByte 59 item).map (fun p => lowerB (trimWS p)) with
  | coding :: params => some (coding, params)
  | [] => none

/-- `aeItems` with its item reader named (`aeItemOf`). -/
theorem aeItems_eq (hs : List (Bytes × Bytes)) :
    aeItems hs = (headerVals hs b!"accept-encoding").flatMap
      (fun v => (splitOnByte 44 v).filterMap aeItemOf) := rfl

/-- The `Accept-Encoding` items when one field in the middle is the list `e₁,…,eₙ`. -/
theorem aeItems_mid (pre post : List (Bytes × Bytes)) (n : Bytes) (es : List Bytes)
    (hne : es ≠ []) (hc : ∀ e ∈ es, 44 ∉ e) :
    aeItems (pre ++ (n, joinWith [44] es) :: post) =
      aeItems pre ++ (if n = b!"accept-encoding" then es.filterMap aeItemOf else []) ++
        aeItems post := by
  rw [aeItems_eq, aeItems_eq, aeItems_eq, headerVals_mid]
  by_cases hn : n = b!"accept-encoding"
  · simp [hn, splitOnByte_joinWith 44 es hne hc]
  · simp [hn]

/-- **Empty list elements are ignored in `Accept-Encoding`** (RFC 9110 §5.6.1.2). Replacing an
`Accept-Encoding` value `e₁,…,eₙ` by any list with the same non-blank elements in the same order
(adding or removing empty or blank elements anywhere) does not change whether the response may be
gzip-compressed. -/
theorem acceptsGzip_ignores_empty (pre post : List (Bytes × Bytes)) (n : Bytes)
    (es es' : List Bytes) (hne : es ≠ []) (hne' : es' ≠ []) (hc : ∀ e ∈ es ++ es', 44 ∉ e)
    (hsame : es.filter (fun e => trimWS e != []) = es'.filter (fun e => trimWS e != [])) :
    acceptsGzip (pre ++ (n, joinWith [44] es) :: post) =
      acceptsGzip (pre ++ (n, joinWith [44] es') :: post) := by
  have hF : ∀ e, trimWS e = [] → aeItemOf e = some ([], []) := fun e hb => aeItem_blank e hb
  have hany : ∀ p : Bytes × List Bytes → Bool, p ([], []) = false →
      (es.filterMap aeItemOf).any p = (es'.filterMap aeItemOf).any p := by
    intro p hp
    rw [filterMap_any_nonblank aeItemOf hF p hp, filterMap_any_nonblank aeItemOf hF p hp es', hsame]
  have hall : ∀ p : Bytes × List Bytes → Bool, p ([], []) = true →
      (es.filterMap aeItemOf).all p = (es'.filterMap aeItemOf).all p := by
    intro p hp
    rw [filterMap_all_nonblank aeItemOf hF p hp, filterMap_all_nonblank aeItemOf hF p hp es', hsame]
  have a1 := hany (fun i => i.1 == b!"gzip") (by decide)
  have a2 := hall (fun i => i.1 != b!"gzip" || !aeRefused i.2) (by decide)
  have a3 := hany (fun i => i.1 == b!"*" && !aeRefused i.2) (by decide)
  simp only [acceptsGzip]
  rw [aeItems_mid pre post n es hne (fun e he => hc e (by simp [he])),
    aeItems_mid pre post n es' hne' (fun e he => hc e (by simp [he]))]
  by_cases hn : n = b!"accept-encoding"
  · simp only [hn, ite_true, List.any_append, List.all_append]
    rw [a1, a2, a3]
  · simp only [hn, ite_false]

/-! ## RFC 9110 §8.6: `Content-Length` on HEAD and 304 -/

/-- **A file answer to HEAD has the head a GET would get** (RFC 9110 §8.6, §9.3.2). For every
request, file and location, the plan for the request with method HEAD has the same status and
the same fields (so the same `Content-Length`) as with method GET, and no body. -/
theorem filePlan_head (types : List (Bytes × Bytes)) (req : Request) (path : Bytes) (size : Nat)
    (mtime : Int) (eff : Settings) (err : Option (Nat × List (Bytes × Bytes))) :
    filePlan types { req with method := b!"HEAD" } path size mtime eff err =
      match filePlan types { req with method := b!"GET" } path size mtime eff err with
      | .plain st hs _ => .plain st hs none
      | .gzip l hd _ => .gzip l hd false := by
  cases err with
  | some e => simp [filePlan]
  | none =>
    simp only [filePlan]
    have hf : fileResponse { req with method := b!"HEAD" } = fileResponse { req with method := b!"GET" } := rfl
    have hg : gzipApplies eff { req with method := b!"HEAD" } = gzipApplies eff { req with method := b!"GET" } := rfl
    rw [hf, hg]
    split <;> simp

/-- **No `Content-Length` on a 304 file answer** (RFC 9110 §8.6, §15.4.5), and no body. For every
request and file answered normally (not as an `error_page`), if the answer is 304 its fields carry
no `Content-Length`, provided the location's `add_header` fields carry none (R28: an accepted
configuration never has one). -/
theorem filePlan_304_no_length (types : List (Bytes × Bytes)) (req : Request) (path : Bytes)
    (size : Nat) (mtime : Int) (eff : Settings) (hs : List (Bytes × Bytes)) (body : Option (Nat × Nat))
    (hadd : ∀ e ∈ eff.addHeaders.getD [], wireName e.1 ≠ b!"content-length")
    (h : filePlan types req path size mtime eff none = .plain 304 hs body) :
    hs.filter (fun f => wireName f.1 == b!"content-length") = [] ∧ body = none := by
  simp only [filePlan] at h
  split at h
  · cases h
  · simp only [FilePlan.plain.injEq] at h
    obtain ⟨hst, rfl, rfl⟩ := h
    have h304 := (fileResponse_304 req (mimeFor types (eff.defaultType.getD b!"text/plain") path)
      size mtime).mp hst
    have hfr : fileResponse req (mimeFor types (eff.defaultType.getD b!"text/plain") path) size mtime =
        { status := 304, headers := [(b!"Last-Modified", httpDate mtime), (b!"ETag", etag size mtime)],
          body := none } := by
      simp [fileResponse, h304]
    rw [hfr]
    refine ⟨?_, by split <;> rfl⟩
    simp only [List.filter_append, List.append_eq_nil_iff]
    have w1 : wireName b!"Last-Modified" = b!"last-modified" := by decide
    have w2 : wireName b!"ETag" = b!"etag" := by decide
    refine ⟨by simp [List.filter_cons, w1, w2], ?_⟩
    rw [List.filter_eq_nil_iff]
    intro f hf heq
    simp only [addFor] at hf
    split at hf
    · exact hadd f hf (by simpa using heq)
    · simp at hf

/-! ## RFC 9110 §10.1.5: `Server` -/

/-- **`Server` is the product name, nothing else** (RFC 9110 §10.1.5: no advertising or other
nonessential information). Its value is `leannginx`, or `leannginx/0.1.0` with
`server_tokens on`; every response's base fields are `Server` and `Date`. -/
theorem serverName_product (tokens : Bool) (date : Bytes) :
    (serverName tokens = b!"leannginx" ∨ serverName tokens = b!"leannginx/0.1.0") ∧
    baseHeaders tokens date = [(b!"Server", serverName tokens), (b!"Date", date)] := by
  cases tokens <;> simp [serverName, baseHeaders]

/-! ## RFC 9110 §11.2, §11.5, §5.6.4: the `Basic` challenge -/

theorem realmQuoted_ok : ∀ l : Bytes, (∀ c ∈ l, c ≠ 34 ∧ fieldByteOk c = true) →
    qsBody (l.flatMap fun c => if c == 92 then [92, 92] else [c]) = true ∧
    qsUnescape (l.flatMap fun c => if c == 92 then [92, 92] else [c]) = l
  | [], _ => ⟨rfl, rfl⟩
  | c :: l, h => by
    have ih := realmQuoted_ok l (fun d hd => h d (by simp [hd]))
    simp only [beq_iff_eq] at ih ⊢
    obtain ⟨h34, hok⟩ := h c (by simp)
    by_cases h92 : c = 92
    · subst h92
      simp only [List.flatMap_cons]
      refine ⟨?_, ?_⟩
      · simp [qsBody, quotedPairB, ih.1]
      · simp [qsUnescape, ih.2]
    · have hb : (c == 92) = false := by simpa using h92
      simp only [List.flatMap_cons, hb, Bool.false_eq_true, ite_false, List.cons_append,
        List.nil_append]
      refine ⟨?_, ?_⟩
      · rw [qsBody.eq_def]; simp [h92, qdtext_of_field c hok h34 h92, ih.1]
      · rw [qsUnescape.eq_def]; simp [h92, ih.2]

/-- **The `Basic` challenge is one well-formed parameter** (RFC 9110 §11.2: each parameter name
once per challenge; §11.5: the realm is sent as a quoted-string; §5.6.3: no whitespace around
`=`). For every configured realm, the challenge is `Basic realm="…"` where the inside of the quotes
is a valid quoted-string body (`qdtext` and quoted-pairs, so its first unescaped `"` is the
closing one), and a recipient reads back the realm with quotes and control bytes removed. -/
theorem authChallenge_quoted (eff : Settings) (realm : Bytes)
    (h : eff.authBasic = some (some realm)) :
    authChallenge eff =
      [(b!"WWW-Authenticate", b!"Basic realm=" ++ [34] ++ realmQuoted realm ++ [34])] ∧
    qsBody (realmQuoted realm) = true ∧
    qsUnescape (realmQuoted realm) = realm.filter (fun c => c != 34 && fieldByteOk c) := by
  have hl : ∀ c ∈ realm.filter (fun c => c != 34 && fieldByteOk c), c ≠ 34 ∧ fieldByteOk c = true := by
    intro c hc
    simp only [List.mem_filter, Bool.and_eq_true, bne_iff_ne, ne_eq] at hc
    exact hc.2
  obtain ⟨h1, h2⟩ := realmQuoted_ok _ hl
  refine ⟨?_, h1, h2⟩
  simp [authChallenge, h]

/-! ## RFC 9112 §5.1, §5.2: whitespace before the colon and obs-fold from the upstream -/

theorem parseField_ws_none (l : Bytes)
    (h : (∃ c, l.head? = some c ∧ isWS c = true) ∨
      (∃ c, (splitFirst 58 l).1.getLast? = some c ∧ isWS c = true)) :
    parseField l = none := by
  unfold parseField
  rcases hs : splitFirst 58 l with ⟨n, _ | v⟩
  · rfl
  · simp only
    have hn : isToken n = false := by
      rcases h with ⟨c, hc, hw⟩ | ⟨c, hc, hw⟩
      · cases n with
        | nil => rfl
        | cons d ds =>
          have := (splitFirst_spec 58 l _ _ hs).2.2 v rfl
          rw [this] at hc
          simp only [List.cons_append, List.head?_cons, Option.some.injEq] at hc
          subst hc
          simp [isToken, ws_not_tchar d hw]
      · rw [hs] at hc
        simp only at hc
        have hm : c ∈ n := List.mem_of_getLast? hc
        simp only [isToken, Bool.and_eq_false_iff, Bool.not_eq_false', List.isEmpty_iff]
        right
        rw [List.all_eq_false]
        exact ⟨c, hm, by simp [ws_not_tchar c hw]⟩
    simp [hn]

/-- A field section with a line that starts with a blank, or has a blank before its colon, does not parse. -/
theorem parseFields_ws_none : ∀ (ls : List Bytes), (∃ l ∈ ls, (∃ c, l.head? = some c ∧ isWS c = true) ∨
      (∃ c, (splitFirst 58 l).1.getLast? = some c ∧ isWS c = true)) → parseFields ls = none
  | [], ⟨_, hl, _⟩ => by simp at hl
  | l :: ls, ⟨l', hl', hw⟩ => by
    simp only [parseFields, bind, Option.bind_eq_none_iff]
    intro f hf
    rcases List.mem_cons.mp hl' with rfl | hm
    · rw [parseField_ws_none l' hw] at hf; cases hf
    · simp [parseFields_ws_none ls ⟨l', hm, hw⟩]

/-- **An upstream head with whitespace before a colon, or an obs-folded line, is refused**
(RFC 9112 §5.1: a proxy removes such whitespace before forwarding; §5.2: it discards a message
with obs-fold or replaces it). If any field line of the upstream's head starts with a space or
tab (obs-fold) or has one just before its first colon, the head does not parse, the verdict is
`bad`, and the client gets 502 instead of the response. -/
theorem upstream_ws_refused (head line : Bytes) (rest : List Bytes) (hl : headLines head = line :: rest)
    (hw : ∃ l ∈ rest, (∃ c, l.head? = some c ∧ isWS c = true) ∨
      (∃ c, (splitFirst 58 l).1.getLast? = some c ∧ isWS c = true)) :
    parseUpstreamHead head = none ∧ upstreamVerdict head = .bad ∧
      upstreamErrorCode .bad = 502 := by
  have hp : parseUpstreamHead head = none := by
    unfold parseUpstreamHead
    rw [hl]
    simp only
    split
    · split
      · split
        · split
          · simp [parseFields_ws_none rest hw]
          · rfl
        · rfl
      · rfl
    · rfl
  exact ⟨hp, by simp [upstreamVerdict, hp], rfl⟩



/-! ## RFC 9110 §7.1, RFC 9112 §3.2.1: the proxy's request target is in origin form -/

/-- Every normalised path starts with `/`. -/
theorem npath_uri_head (np : NPath) : np.uri.head? = some 47 := by
  unfold NPath.uri
  cases np.segs <;> simp

/-- `percentEncode` keeps a leading `/`. -/
theorem percentEncode_head (l : Bytes) (h : l.head? = some 47) : (percentEncode l).head? = some 47 := by
  cases l with
  | nil => cases h
  | cons c t =>
    simp only [List.head?_cons, Option.some.injEq] at h
    subst h
    simp [percentEncode, show pathSafeByte 47 = true by decide]

/-- `percentEncodeStrict` keeps a leading `/`. -/
theorem percentEncodeStrict_head (l : Bytes) (h : l.head? = some 47) :
    (percentEncodeStrict l).head? = some 47 := by
  cases l with
  | nil => cases h
  | cons c t =>
    simp only [List.head?_cons, Option.some.injEq] at h
    subst h
    simp [percentEncodeStrict, show proxySafeByte 47 = true by decide]

/-- Adding a query keeps a leading `/`. -/
theorem withQuery_head (u : Bytes) (q : Option Bytes) (h : u.head? = some 47) :
    (withQuery u q).head? = some 47 := by
  cases u with
  | nil => cases h
  | cons c t => cases q <;> simp_all [withQuery]

/-- **The target routing hands the proxy is in origin form.** If routing answers with a proxy
action, its target starts with `/` (the routed path, or the `proxy_pass` URI part when that starts
with `/`, as every parsed one does, `parseUpstream_uri_rooted`), followed by the query. -/
theorem route_proxy_origin (h : HttpConf) (sv : Server) (req : Request) (v : Vars) (np : NPath)
    (o : Bytes → Option Kind) (up : Upstream) (target : Bytes)
    (hr : (route h sv req v np).run o = .proxy up target)
    (hu : ∀ u, up.uri = some u → u.head? = some 47) : target.head? = some 47 := by
  unfold route at hr
  split at hr
  · exact absurd hr (by unfold retAction; split <;> (try split) <;> simp [Step.run])
  · simp only at hr
    split at hr
    · exact absurd hr (by unfold retAction; split <;> (try split) <;> simp [Step.run])
    · split at hr
      · simp [Step.run] at hr
      · split at hr
        · simp [Step.run] at hr
        · simp only [Step.run, Action.proxy.injEq] at hr
          obtain ⟨rfl, rfl⟩ := hr
          apply withQuery_head
          split
          · rename_i u hu'
            have h1 := percentEncode_head u (hu u hu')
            cases hp : percentEncode u with
            | nil => rw [hp] at h1; cases h1
            | cons c t => rw [hp] at h1; simpa using h1
          · exact percentEncodeStrict_head _ (npath_uri_head np)
    · split at hr
      · simp [Step.run] at hr
      · split at hr
        · exact absurd hr (Proofs.noProxy_run o _ (Proofs.tryFiles_noProxy _ _ _ _ _ _ _) up target)
        · exact absurd hr (Proofs.noProxy_run o _ (Proofs.serveStatic_noProxy _ _ _ _) up target)

/-- **Whole answer: a proxied request is sent in origin form** (RFC 9110 §7.1: authority-form and
asterisk-form are for CONNECT and OPTIONS only; RFC 9112 §3.2.1: a client sends the absolute path,
`/` when it is empty, and the query). Whatever internal redirects and `error_page` hops the request
went through, the target of a proxied answer starts with `/`, given a `proxy_pass` URI part that
starts with `/` (every parsed one does). -/
theorem serveRequest_proxy_origin (h : HttpConf) (port : Nat) (req : Request) (vars : Server → Vars)
    (users : Bytes → List (Bytes × Bytes)) (o : Bytes → Option Kind) (up : Upstream) (t m : Bytes)
    (fwd : Bool) (adds : List (Bytes × Bytes)) (sets : List (Bytes × Bytes)) (pv : Vars)
    (hr : (serveRequest h port req vars users).run o = .proxy up t m fwd adds sets pv)
    (hu : ∀ u, up.uri = some u → u.head? = some 47) : t.head? = some 47 := by
  have hs : ((serveRequest h port req vars users).run o).source = some (.proxy up t) := by
    rw [hr]; rfl
  obtain ⟨_, sv, np', req', v', _, hra, _⟩ := serveRequest_content_authorized h port req vars users o _ hs
  rcases routeAuth_cases h sv req' v' np' users (header? req.headers b!"authorization") with
    he | he | he <;> rw [he] at hra
  · simp [Step.run] at hra
  · simp [Step.run] at hra
  · exact route_proxy_origin h sv req' v' np' o up t hra hu

/-- Every `proxy_pass` URI part that parses starts with `/`. -/
theorem parseUpstream_uri_rooted (u : Bytes) (up : Upstream) (h : parseUpstream u = .ok up) :
    ∀ p, up.uri = some p → p.head? = some 47 := by
  intro p hp
  unfold parseUpstream at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  repeat' (first | split at h | (cases h; done))
  all_goals (cases h; simp only [Option.map_eq_map, Option.map_eq_some_iff] at hp ⊢)
  all_goals (obtain ⟨q, _, rfl⟩ := hp; rfl)

/-! ## RFC 9110 §5.3: no field the server generates twice -/

/-- **A file answer names no field twice** (RFC 9110 §5.3: a sender does not generate several
field lines with the same name unless the field is a list). For every request, file and location
without `add_header`, the head of a file answer (`Server`, `Date`, the plan's fields,
`Connection`) has pairwise distinct field names: for 200, 206, 304 and 416, and for the gzip
encoding with or without `Vary`. -/
theorem filePlan_fields_distinct (types : List (Bytes × Bytes)) (req : Request) (path : Bytes)
    (size : Nat) (mtime : Int) (eff : Settings) (tokens : Bool) (date : Bytes) (keep : Bool)
    (hadd : eff.addHeaders.getD [] = []) :
    (∀ st hs b, filePlan types req path size mtime eff none = .plain st hs b →
      ((baseHeaders tokens date ++ hs ++ [connHeader keep]).map (fun f => wireName f.1)).Nodup) ∧
    (∀ l hd sb, filePlan types req path size mtime eff none = .gzip l hd sb →
      ∀ z, ((baseHeaders tokens date ++ hd z ++ [connHeader keep]).map (fun f => wireName f.1)).Nodup) := by
  have ha : ∀ c, addFor (eff.addHeaders.getD []) c = [] := by
    intro c; rw [hadd]; simp [addFor]
  constructor
  · intro st hs b h
    simp only [filePlan] at h
    split at h
    · cases h
    · simp only [FilePlan.plain.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      rw [ha]
      unfold fileResponse
      dsimp only
      split
      · simp only [baseHeaders, connHeader, List.map, List.cons_append, List.nil_append,
          List.append_nil]
        decide
      · cases chosenRange req size (etag size mtime) (httpDate mtime) <;>
          simp only [rangeResponse, baseHeaders, connHeader, List.map, List.cons_append,
            List.nil_append, List.append_nil] <;> decide
  · intro l hd sb h z
    simp only [filePlan] at h
    split at h
    · simp only [FilePlan.gzip.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      rw [ha]
      cases eff.gzipVary.getD false <;>
        simp only [gzipHeaders, baseHeaders, connHeader, List.map, List.cons_append, List.nil_append,
          List.append_nil, ite_true, ite_false, Bool.false_eq_true] <;> decide
    · cases h

/-- **The proxy's own fields never repeat a relayed one** (RFC 9110 §5.3). The fields the proxy
generates in a proxied response (`Server`, `Date`, `Content-Length`, `Connection`) are never among
the upstream fields it relays, so it adds no second line to any upstream field (an `add_header`
field may, as in nginx). -/
theorem relayable_disjoint_generated (hs : List (Bytes × Bytes)) :
    ∀ f ∈ relayable hs,
      wireName f.1 ∉ [b!"server", b!"date", b!"content-length", b!"connection"] := by
  intro f hf hm
  have := (relayable_spec hs f hf).2.1
  apply this
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hm
  rcases hm with h | h | h | h <;> rw [h] <;> decide

end LeanNginx.Spec
