import LeanNginx.SpecShellConn
import LeanNginx.SpecCond
import LeanTLS.Server

/-!
# RFC rows of the second round: fields the server ignores, forwarded conditionals, status
classes, and what the TLS link must do

* `answerRequest_dropField`, `filePlan_dropField`: removing every field of one name from a request
  changes neither the answer nor a file's plan, unless the name is one the server reads
  (non-interference, RFC 9110 §7.8 `Upgrade` in HTTP/1.0, §13.1.5 `If-Range` without range
  support, §14.4 `Content-Range` in a request).
* `forwardable_conditional`: conditional fields are forwarded (RFC 9110 §13.2.1).
* `upstreamFraming_class`: an upstream status is framed as the `x00` of its class (RFC 9110 §15).
* `tls_records`: what a TLS connection hands to its link, as TLS records: application data, then
  one `close_notify`, last (RFC 9112 §9.7, §9.8); `TlsContract` is what LeanTLS must do with it.
-/

namespace LeanNginx.Spec
open LeanNginx LeanNginx.Shell LeanNginx.Model LeanNginx.Proofs

/-! ## Non-interference: fields the server does not read -/

/-- The request without its fields named `x` (field names are held lower-cased, R40). -/
def dropField (x : Bytes) (req : Request) : Request :=
  { req with headers := req.headers.filter (fun f => f.1 != x) }

/-- The request fields the answer (`answerRequest`) reads: the credentials and the preconditions
an in-memory answer evaluates. -/
def answerFields : List Bytes :=
  [b!"authorization", b!"if-match", b!"if-none-match", b!"if-modified-since",
   b!"if-unmodified-since"]

/-- The request fields a file's plan (`filePlan`) reads: the preconditions, `If-Range`, `Range`
and `Accept-Encoding`. -/
def fileFields : List Bytes :=
  [b!"if-match", b!"if-none-match", b!"if-modified-since", b!"if-unmodified-since",
   b!"if-range", b!"range", b!"accept-encoding"]

theorem headerVals_cons_eq (a b n : Bytes) (t : List (Bytes × Bytes)) :
    headerVals ((a, b) :: t) n = (if a = n then [b] else []) ++ headerVals t n := by
  unfold headerVals
  by_cases h : a = n <;> simp [h]

theorem headerVals_filter_ne (x n : Bytes) (h : n ≠ x) :
    ∀ hs : List (Bytes × Bytes), headerVals (hs.filter (fun f => f.1 != x)) n = headerVals hs n
  | [] => rfl
  | (a, b) :: t => by
    have ih := headerVals_filter_ne x n h t
    by_cases ha : a = x
    · subst ha
      have hn : a ≠ n := fun e => h e.symm
      have e1 : List.filter (fun f : Bytes × Bytes => f.1 != a) ((a, b) :: t) =
          List.filter (fun f : Bytes × Bytes => f.1 != a) t := by simp
      rw [e1, ih, headerVals_cons_eq]
      simp [hn]
    · have e1 : List.filter (fun f : Bytes × Bytes => f.1 != x) ((a, b) :: t) =
          (a, b) :: List.filter (fun f : Bytes × Bytes => f.1 != x) t := by simp [ha]
      rw [e1, headerVals_cons_eq, headerVals_cons_eq, ih]

theorem headerOpt_filter_ne (x n : Bytes) (h : n ≠ x) (hs : List (Bytes × Bytes)) :
    header? (hs.filter (fun f => f.1 != x)) n = header? hs n := by
  simp only [header?, headerVals_filter_ne x n h hs]

theorem routeAuth_headers (h : HttpConf) (sv : Server) (req : Request) (v : Vars) (np : NPath)
    (users : Bytes → List (Bytes × Bytes)) (authz : Option Bytes) (hs : List (Bytes × Bytes)) :
    routeAuth h sv { req with headers := hs } v np users authz = routeAuth h sv req v np users authz :=
  rfl

theorem serveLoop_congr (c c' : ServeCtx)
    (hhop : ∀ np q m, c'.hop np q m = c.hop np q m)
    (hof : ∀ np q m e a, hopOf c' np q m e a = hopOf c np q m e a)
    (hgate : ∀ np n, c'.gate np n = c.gate np n) (hlim : ∀ np, c'.limits np = c.limits np) :
    ∀ fuel np q m e, serveLoop c' fuel np q m e = serveLoop c fuel np q m e
  | 0, _, _, _, _ => rfl
  | fuel + 1, np, q, m, e => by
    have ih := serveLoop_congr c c' hhop hof hgate hlim fuel
    have hat : ∀ np q m n, c'.hopAt np q m n = c.hopAt np q m n := fun np q m n => by
      simp only [ServeCtx.hopAt, hgate, hhop]
    simp only [serveLoop, hat, hof, ih, hgate, hlim]

theorem condFinal_headers (h : HttpConf) (req : Request) (hs : List (Bytes × Bytes))
    (hp : condOutcome { req with headers := hs } = condOutcome req) :
    condFinal h { req with headers := hs } = condFinal h req := by
  funext f
  unfold condFinal
  rw [hp]

/-- **Routing, limits, access control and authentication read no field but `Authorization`**
(RFC 9110 §13.2.1: preconditions are evaluated after the server's normal checks, which do not
look at them). Two requests that differ only in their fields, with the same `Authorization`, get
the same `serveRequest` program, so the same answer for every file system. -/
theorem serveRequest_headers (h : HttpConf) (port : Nat) (req : Request) (vars : Server → Vars)
    (users : Bytes → List (Bytes × Bytes)) (hs : List (Bytes × Bytes))
    (ha : header? hs b!"authorization" = header? req.headers b!"authorization") :
    serveRequest h port { req with headers := hs } vars users = serveRequest h port req vars users := by
  unfold serveRequest
  dsimp only
  rw [ha]
  cases selectServer h.servers port req.host with
  | none => rfl
  | some sv =>
    cases normalizePath req.path with
    | none => rfl
    | some np =>
      exact serveLoop_congr _ _ (fun _ _ _ => rfl) (fun _ _ _ _ _ => rfl) (fun _ _ => rfl)
        (fun _ => rfl) _ _ _ _ _

/-- **The answer depends on the request's fields only through `Authorization` and the
preconditions.** Two requests that differ only in their fields, with the same `Authorization`
and the same outcome of every in-memory precondition, get the same answer (for the same
variables). -/
theorem answerRequest_headers (h : HttpConf) (port : Nat) (tls : Bool) (sni : Option Bytes)
    (req : Request) (vars : Server → Vars) (users : Bytes → List (Bytes × Bytes))
    (hs : List (Bytes × Bytes))
    (ha : header? hs b!"authorization" = header? req.headers b!"authorization")
    (hp : condOutcome { req with headers := hs } = condOutcome req) :
    answerRequest h port tls sni { req with headers := hs } vars users =
      answerRequest h port tls sni req vars users := by
  have hsr := serveRequest_headers h port req vars users hs ha
  unfold answerRequest
  rw [condFinal_headers h req hs hp, hsr]
  rfl

theorem preconditions_filter_ne (x : Bytes) (h1 : b!"if-match" ≠ x) (h2 : b!"if-unmodified-since" ≠ x)
    (h3 : b!"if-none-match" ≠ x) (h4 : b!"if-modified-since" ≠ x) (m : Bytes)
    (hs : List (Bytes × Bytes)) (tag : Option Bytes) (lm : Option Int) :
    preconditions m (hs.filter (fun f => f.1 != x)) tag lm = preconditions m hs tag lm := by
  simp only [preconditions, headerOpt_filter_ne x _ h1 hs, headerOpt_filter_ne x _ h2 hs,
    headerOpt_filter_ne x _ h3 hs, headerOpt_filter_ne x _ h4 hs]

theorem ne_of_not_mem_list {x : Bytes} {l : List Bytes} (hx : x ∉ l) {y : Bytes} (hy : y ∈ l) :
    y ≠ x := fun e => hx (e ▸ hy)

/-- **Non-interference of the fields the answer does not read** (RFC 9110 §7.8, §13.1.5, §14.4).
For every field name `x` other than `Authorization` and the four preconditions of an in-memory
answer, removing every `x` field from a request leaves the server's answer unchanged (for the
same variables; a configuration can still read any field through `$http_x`). -/
theorem answerRequest_dropField (x : Bytes) (hx : x ∉ answerFields) (h : HttpConf) (port : Nat)
    (tls : Bool) (sni : Option Bytes) (req : Request) (vars : Server → Vars)
    (users : Bytes → List (Bytes × Bytes)) :
    answerRequest h port tls sni (dropField x req) vars users =
      answerRequest h port tls sni req vars users :=
  answerRequest_headers h port tls sni req vars users _
    (headerOpt_filter_ne x _ (ne_of_not_mem_list hx (by simp [answerFields])) _)
    (by
      simp only [condOutcome]
      rw [preconditions_filter_ne x (ne_of_not_mem_list hx (by simp [answerFields]))
        (ne_of_not_mem_list hx (by simp [answerFields])) (ne_of_not_mem_list hx (by simp [answerFields]))
        (ne_of_not_mem_list hx (by simp [answerFields]))])

theorem acceptsGzip_filter_ne (x : Bytes) (h : b!"accept-encoding" ≠ x) (hs : List (Bytes × Bytes)) :
    acceptsGzip (hs.filter (fun f => f.1 != x)) = acceptsGzip hs := by
  unfold acceptsGzip aeItems
  rw [headerVals_filter_ne x _ h hs]

/-- **Non-interference for files.** For every field name `x` other than the preconditions,
`If-Range`, `Range` and `Accept-Encoding`, removing every `x` field from a request leaves a file's
plan (status, fields, bytes) unchanged. -/
theorem filePlan_dropField (x : Bytes) (hx : x ∉ fileFields) (types : List (Bytes × Bytes))
    (req : Request) (path : Bytes) (size : Nat) (mtime now : Int) (eff : Settings)
    (err : Option (Nat × List (Bytes × Bytes))) :
    filePlan types (dropField x req) path size mtime now eff err =
      filePlan types req path size mtime now eff err := by
  have hm : ∀ {y}, y ∈ fileFields → y ≠ x := fun hy => ne_of_not_mem_list hx hy
  have hp : ∀ m tag lm, preconditions m (req.headers.filter (fun f => f.1 != x)) tag lm =
      preconditions m req.headers tag lm := fun m tag lm =>
    preconditions_filter_ne x (hm (by simp [fileFields])) (hm (by simp [fileFields]))
      (hm (by simp [fileFields])) (hm (by simp [fileFields])) m _ tag lm
  have hr := headerOpt_filter_ne x _ (hm (by simp [fileFields] : b!"range" ∈ fileFields)) req.headers
  have hir := headerOpt_filter_ne x _ (hm (by simp [fileFields] : b!"if-range" ∈ fileFields)) req.headers
  have hg := acceptsGzip_filter_ne x (hm (by simp [fileFields])) req.headers
  have hrf : ∀ size, rangeFor (dropField x req) size = rangeFor req size := by
    intro size
    unfold rangeFor dropField
    dsimp only
    rw [hr]
  have hfa : ∀ size tag lm now, fileAnswer (dropField x req) size tag lm now =
      fileAnswer req size tag lm now := by
    intro size tag lm now
    unfold fileAnswer
    rw [hrf]
    unfold dropField
    dsimp only
    simp only [hp, hir]
  have hfr : ∀ mime size mtime now tag, fileResponse (dropField x req) mime size mtime now tag =
      fileResponse req mime size mtime now tag := by
    intro mime size mtime now tag
    unfold fileResponse
    simp only [hfa]
  have hga : ∀ mime size, gzipApplies eff (dropField x req) mime size = gzipApplies eff req mime size := by
    intro mime size
    unfold gzipApplies dropField
    dsimp only
    rw [hg, hr]
  have hga' : ∀ (r : Request) mime size, gzipApplies eff (dropField x r) mime size =
      gzipApplies eff r mime size := by
    intro r mime size
    unfold gzipApplies dropField
    dsimp only
    rw [acceptsGzip_filter_ne x (hm (by simp [fileFields])) r.headers,
      headerOpt_filter_ne x _ (hm (by simp [fileFields] : b!"range" ∈ fileFields)) r.headers]
  have hwr : withoutRange (dropField x req) = dropField x (withoutRange req) := by
    unfold withoutRange dropField
    simp only [List.filter_filter, Bool.and_comm]
  unfold filePlan
  simp only [hga, hfr, hwr, hga']
  rfl

/-- Keep-alive (`Connection`) and `100 Continue` (`Expect`) read only their own fields. -/
theorem keep_continue_dropField (x : Bytes) (req : Request) :
    (b!"connection" ≠ x → (dropField x req).keepAlive = req.keepAlive) ∧
    (b!"expect" ≠ x → (dropField x req).wants100Continue = req.wants100Continue) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · unfold Request.keepAlive dropField
    dsimp only
    rw [headerVals_filter_ne x _ h]
  · unfold Request.wants100Continue dropField
    dsimp only
    rw [headerOpt_filter_ne x _ h]

/-- `Upgrade`, `Content-Range` and `If-Range` are not among the fields the answer reads;
`Upgrade` and `Content-Range` are not among those a file's plan reads. -/
theorem ignored_fields :
    b!"upgrade" ∉ answerFields ∧ b!"upgrade" ∉ fileFields ∧ b!"content-range" ∉ answerFields ∧
    b!"content-range" ∉ fileFields ∧ b!"if-range" ∉ answerFields := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-! ## Conditional fields are forwarded (RFC 9110 §13.2.1) -/

/-- The conditional request fields of RFC 9110 §13.1. -/
def conditionalFields : List Bytes :=
  [b!"if-match", b!"if-none-match", b!"if-modified-since", b!"if-unmodified-since", b!"if-range"]

/-- **A conditional field is forwarded** unless the client itself named it in `Connection` (which
makes it hop-by-hop, §7.6.1). -/
theorem forwardable_conditional (hs : List (Bytes × Bytes)) (f : Bytes × Bytes) (hf : f ∈ hs)
    (hc : wireName f.1 ∈ conditionalFields) (hn : wireName f.1 ∉ connTokens hs) :
    f ∈ forwardable hs := by
  unfold forwardable
  rw [List.mem_filter]
  refine ⟨hf, ?_⟩
  have h1 : hopByHop.contains (wireName f.1) = false := by
    simp only [conditionalFields, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with h | h | h | h | h <;> rw [h] <;> decide
  have h2 : (connTokens hs).contains (wireName f.1) = false := by simpa using hn
  rw [h1, h2]
  rfl

/-! ## Status classes of the upstream's answer (RFC 9110 §15) -/

/-- **An upstream status is framed as the `x00` of its class**: for a final status other than
204 and 304 (whose meaning the proxy knows and which have no content), how the body is delimited
is decided exactly as for `200`, `300`, `400` or `500`. -/
theorem upstreamFraming_class (code : Nat) (hs : List (Bytes × Bytes)) (h2 : 200 ≤ code)
    (h6 : code < 600) (h204 : code ≠ 204) (h304 : code ≠ 304) :
    upstreamFraming code hs = upstreamFraming (code / 100 * 100) hs := by
  have hb1 : bodyless code = false := by
    unfold bodyless
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
    omega
  have hb2 : bodyless (code / 100 * 100) = false := by
    unfold bodyless
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
    omega
  unfold upstreamFraming
  simp only [hb1, hb2]

/-! ## TLS: what the shell hands to the TLS link, and what LeanTLS must do with it -/

/-- The `close_notify` alert's body: level warning (1), description `close_notify` (0). -/
def closeNotify : Bytes := [1, 0]

/-- The TLS record (content type and content) an event of the TLS channel asks for: a write of
data is application data (23), a close is the `close_notify` alert (21); an empty write is no
record. -/
def tlsRec : Ev → List (UInt8 × Bytes)
  | .send .tls b => if b.data.toList = [] then [] else [(23, b.data.toList)]
  | .close .tls => [(21, closeNotify)]
  | _ => []

/-- The records a trace asks the TLS link for, in order. -/
def tlsPlan (es : List Ev) : List (UInt8 × Bytes) := es.flatMap tlsRec

theorem tlsPlan_clean : ∀ es : List Ev, Clean .tls es →
    (∀ r ∈ tlsPlan es, r.1 = 23 ∧ r.2 ≠ []) ∧ (tlsPlan es).flatMap (·.2) = txData .tls es
  | [], _ => by simp [tlsPlan, txData]
  | e :: t, hc => by
    have hct : Clean .tls t := fun x hx => hc x (List.mem_cons_of_mem _ hx)
    have he := (hc e (by simp)).1
    obtain ⟨ih1, ih2⟩ := tlsPlan_clean t hct
    have hsplit : tlsPlan (e :: t) = tlsRec e ++ tlsPlan t := by simp [tlsPlan]
    have htx : txData .tls (e :: t) = txData .tls [e] ++ txData .tls t := by
      rw [← txData_append]; rfl
    rw [hsplit, htx]
    have hrec : (∀ r ∈ tlsRec e, r.1 = 23 ∧ r.2 ≠ []) ∧ (tlsRec e).flatMap (·.2) = txData .tls [e] := by
      rcases e with ⟨c, r⟩ | ⟨c, b⟩ | c | ⟨u, i⟩ | u
      · cases c <;> simp [tlsRec, txData]
      · cases c with
        | tls =>
          by_cases hb : b.data.toList = []
          · simp [tlsRec, txData, hb]
          · simp [tlsRec, txData, hb]
        | client => simp [tlsRec, txData]
        | up i => simp [tlsRec, txData]
      · cases c with
        | tls => exact absurd rfl he
        | client => simp [tlsRec, txData]
        | up i => simp [tlsRec, txData]
      · simp [tlsRec, txData]
      · simp [tlsRec, txData]
    refine ⟨fun r hr => ?_, by rw [List.flatMap_append, hrec.2, ih2]⟩
    rcases List.mem_append.mp hr with hr | hr
    · exact hrec.1 r hr
    · exact ih1 r hr

/-- **What a TLS connection asks of its link** (RFC 9112 §9.7, §9.8). For every connection on an
`ssl` port (a `ConnTrace` on the TLS channel, R43), the records it asks the link for are
application data records (content type 23, never empty) carrying, in order, exactly the HTTP bytes
the connection sends, followed by exactly one `close_notify` alert, which is the last record. -/
theorem tls_records (cx : Shell.Ctx) (sc : Bytes) (sni : Option Bytes) (p : Bytes) (es : List Ev)
    (h : ConnTrace cx .tls sc sni p es) :
    ∃ pre, tlsPlan es = pre ++ [(21, closeNotify)] ∧ (∀ r ∈ pre, r.1 = 23 ∧ r.2 ≠ []) ∧
      pre.flatMap (·.2) = txData .tls es := by
  obtain ⟨es', L, rfl, hc, hL⟩ := connTrace_end h
  have hL' : tlsPlan L = [] ∧ txData .tls L = [] := by
    rcases hL with rfl | ⟨x, rfl, -⟩
    · simp [tlsPlan, txData]
    · simp [tlsPlan, tlsRec, txData]
  obtain ⟨h1, h2⟩ := tlsPlan_clean es' hc
  refine ⟨tlsPlan es', ?_, h1, ?_⟩
  · simp only [tlsPlan, List.flatMap_append] at hL' ⊢
    rw [hL'.1]
    simp [tlsRec]
  · rw [h2, txData_append, txData_append, hL'.2]
    simp [txData]

/-- **The contract leannginx needs from LeanTLS** (`LeanTLS.Server.Conn`), stated over LeanTLS's
own record functions, with no hypothesis: `Conn.write c data` (for non-empty `data`) sends
`(sealChunks keys seq 23 data).1` and advances the sequence number to its `.2`; this contract says
those bytes are consecutive records, each sealed (`sealRecord`) with content type 23
(application data) under consecutive sequence numbers, whose contents are non-empty pieces of at
most 2^14 bytes that make up `data` in order (RFC 8446 §5.1, §5.2). `Conn.close` sends
`sealRecord key iv seq 21 closeNotify`; this contract says that record opens, with the same key,
IV and sequence number, to the alert `close_notify` (RFC 8446 §6.1). -/
def TlsContract : Prop :=
  (∀ (keys : LeanTLS.TLS13.TrafficKeys) (seq : Nat) (data : ByteArray), 0 < data.size →
    ∃ parts : List ByteArray,
      parts.flatMap (·.data.toList) = data.data.toList ∧
      (∀ q ∈ parts, 0 < q.size ∧ q.size ≤ 16384) ∧
      (LeanTLS.Server.sealChunks keys seq 23 data).2 = seq + parts.length ∧
      (LeanTLS.Server.sealChunks keys seq 23 data).1.data.toList =
        ((List.range parts.length).zip parts).flatMap (fun x =>
          (LeanTLS.Record.sealRecord keys.key keys.iv (seq + x.1) 23 x.2).data.toList)) ∧
  (∀ (key iv : ByteArray) (seq : Nat),
    let r := LeanTLS.Record.sealRecord key iv seq 21 ⟨closeNotify.toArray⟩
    LeanTLS.Record.openRecord key iv seq (r.extract 0 5) (r.extract 5 r.size) =
      some (⟨closeNotify.toArray⟩, 21))

/-- The `close_notify` half of the contract holds: it is LeanTLS's record round-trip
(`openRecord_sealRecord`). -/
theorem tlsContract_close (key iv : ByteArray) (seq : Nat) :
    let r := LeanTLS.Record.sealRecord key iv seq 21 ⟨closeNotify.toArray⟩
    LeanTLS.Record.openRecord key iv seq (r.extract 0 5) (r.extract 5 r.size) =
      some (⟨closeNotify.toArray⟩, 21) :=
  LeanTLS.Record.openRecord_sealRecord key iv seq 21 (by decide) _

end LeanNginx.Spec
