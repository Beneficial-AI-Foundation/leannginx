import LeanNginx.SpecRfc
/-!
# Every field line the server writes is a `field-line` (RFC 9110 §5, RFC 9112 §5)

The grammar is written here from the RFC's ABNF, independently of the code:

    field-line   = field-name ":" OWS field-value OWS        (RFC 9112 §5)
    field-name   = token                                      (RFC 9110 §5.1)
    token        = 1*tchar                                    (RFC 9110 §5.6.2)
    tchar        = "!" / "#" / "$" / "%" / "&" / "'" / "*" / "+" / "-" / "." /
                   "^" / "_" / "`" / "|" / "~" / DIGIT / ALPHA
    field-value  = *field-content                             (RFC 9110 §5.5)
    field-content = field-vchar [ 1*( SP / HTAB / field-vchar ) field-vchar ]
    field-vchar  = VCHAR / obs-text ; VCHAR = %x21-7E, obs-text = %x80-FF

A `field-value` is therefore empty, or a string of `field-vchar`, SP and HTAB that starts and
ends with a `field-vchar` (`FieldValueRfc`). Every response head (`renderHead`) and every request
head towards an upstream (`proxyHead`) writes its fields with `renderField`; `renderField` writes
exactly one such line for every field, whatever bytes the name and value had (operator text from
`add_header` and `proxy_set_header`, a `return` URL in `Location`, a relayed upstream value):
names keep their `tchar`s (and a name with none, which `nginx -t` and the parsers never let
through, is written `X`), values keep their legal field bytes without leading or trailing blanks.
-/
namespace LeanNginx.Spec
open LeanNginx LeanNginx.Proofs

/-- RFC 9110 §5.6.2 `tchar`. -/
def TCharRfc (c : UInt8) : Prop :=
  (0x30 ≤ c ∧ c ≤ 0x39) ∨ (0x41 ≤ c ∧ c ≤ 0x5A) ∨ (0x61 ≤ c ∧ c ≤ 0x7A) ∨
    c ∈ ([0x21, 0x23, 0x24, 0x25, 0x26, 0x27, 0x2A, 0x2B, 0x2D, 0x2E, 0x5E, 0x5F, 0x60, 0x7C,
      0x7E] : List UInt8)

instance (c : UInt8) : Decidable (TCharRfc c) := by unfold TCharRfc; infer_instance

/-- RFC 9110 §5.6.2 `token`: one or more `tchar`. -/
def TokenRfc (b : Bytes) : Prop := b ≠ [] ∧ ∀ c ∈ b, TCharRfc c

/-- RFC 9110 §5.5 `field-vchar`: `VCHAR` or `obs-text`. -/
def FieldVCharRfc (c : UInt8) : Prop := (0x21 ≤ c ∧ c ≤ 0x7E) ∨ 0x80 ≤ c

instance (c : UInt8) : Decidable (FieldVCharRfc c) := by unfold FieldVCharRfc; infer_instance

/-- RFC 9110 §5.5 `field-value = *field-content`: `field-vchar`, SP and HTAB, neither starting
nor ending with SP or HTAB. -/
def FieldValueRfc (v : Bytes) : Prop :=
  (∀ c ∈ v, FieldVCharRfc c ∨ c = 0x20 ∨ c = 0x09) ∧
  (∀ c, v.head? = some c → FieldVCharRfc c) ∧ (∀ c, v.getLast? = some c → FieldVCharRfc c)

/-- RFC 9112 §5 `field-line` followed by its CRLF, with the OWS the server writes (one SP before
the value, none after). -/
def FieldLineRfc (l : Bytes) : Prop :=
  ∃ n v, l = n ++ [0x3A, 0x20] ++ v ++ [0x0D, 0x0A] ∧ TokenRfc n ∧ FieldValueRfc v

theorem tchar_rfc_nat : ∀ n, n < 256 → isTChar n.toUInt8 = true → TCharRfc n.toUInt8 := by
  decide +kernel

theorem fieldByte_rfc_nat : ∀ n, n < 256 → fieldByteOk n.toUInt8 = true →
    FieldVCharRfc n.toUInt8 ∨ n.toUInt8 = 0x20 ∨ n.toUInt8 = 0x09 := by
  decide +kernel

theorem fieldByte_vchar_nat : ∀ n, n < 256 → fieldByteOk n.toUInt8 = true → isWS n.toUInt8 = false →
    FieldVCharRfc n.toUInt8 := by
  decide +kernel

theorem cleanName_token (n : Bytes) : TokenRfc (cleanName n) :=
  ⟨cleanName_ne_nil n, fun c hc =>
    u8_forall_rfc (P := fun c => isTChar c = true → TCharRfc c) tchar_rfc_nat c (mem_cleanName n c hc)⟩

theorem cleanValue_fieldValue (v : Bytes) : FieldValueRfc (cleanValue v) := by
  have hb : ∀ c ∈ cleanValue v, fieldByteOk c = true := fun c hc => mem_cleanValue v c hc
  have hv : ∀ c ∈ cleanValue v, isWS c = false → FieldVCharRfc c := fun c hc hw =>
    u8_forall_rfc (P := fun c => fieldByteOk c = true → isWS c = false → FieldVCharRfc c)
      fieldByte_vchar_nat c (hb c hc) hw
  refine ⟨fun c hc => u8_forall_rfc
      (P := fun c => fieldByteOk c = true → FieldVCharRfc c ∨ c = 0x20 ∨ c = 0x09)
      fieldByte_rfc_nat c (hb c hc), fun c h => ?_, fun c h => ?_⟩
  · exact hv c (List.mem_of_head? h) (trimWS_head _ c h)
  · exact hv c (List.mem_of_getLast? h) (trimWS_last _ c h)

/-- **Every field line `renderField` writes is a `field-line`** (RFC 9112 §5), for every name
and value. -/
theorem renderField_fieldLine (f : Bytes × Bytes) : FieldLineRfc (renderField f) :=
  ⟨cleanName f.1, cleanValue f.2, by simp [renderField, crlf], cleanName_token f.1,
    cleanValue_fieldValue f.2⟩

/-- **Every response head is a status line, one `field-line` per field, and the empty line**
(RFC 9112 §2.1, §4, §5; RFC 9110 §2.2: no protocol element that does not match its ABNF), for
every status and every list of fields: the fields' names and values may come from anywhere
(the configuration, the client, the upstream). -/
theorem renderHead_grammar (code : Nat) (hs : List (Bytes × Bytes)) :
    ∃ ls : List Bytes, renderHead code hs = statusLine code ++ ls.flatten ++ [0x0D, 0x0A] ∧
      ls.length = hs.length ∧ ∀ l ∈ ls, FieldLineRfc l :=
  ⟨hs.map renderField, by simp [renderHead, List.flatMap, crlf], by simp,
    fun l hl => by
      obtain ⟨f, _, rfl⟩ := List.mem_map.mp hl
      exact renderField_fieldLine f⟩

/-- **The same for every request head sent to an upstream** (`proxyHead`): its request line, then
one `field-line` per field, then the empty line. -/
theorem proxyHead_grammar (method target : Bytes) (fs : List (Bytes × Bytes)) :
    ∃ ls : List Bytes, proxyHead method target fs = upstreamLine method target ++ ls.flatten ++ [0x0D, 0x0A] ∧
      ls.length = fs.length ∧ ∀ l ∈ ls, FieldLineRfc l :=
  ⟨fs.map renderField, by simp [proxyHead, List.flatMap, crlf], by simp,
    fun l hl => by
      obtain ⟨f, _, rfl⟩ := List.mem_map.mp hl
      exact renderField_fieldLine f⟩

/-- **A recipient can parse every field line the server writes** (RFC 9110 §2.3): the server's
own field parser (`parseField`, which reads requests) reads each line back as the lower-cased
name and the value, whatever their length. -/
theorem parseField_renderField (f : Bytes × Bytes) :
    parseField (cleanName f.1 ++ [58, 32] ++ cleanValue f.2) = some (lowerB (cleanName f.1), cleanValue f.2) := by
  have h58 : (58 : UInt8) ∉ cleanName f.1 := fun h => (cleanName_safe f.1 58 h).2.2.2.2 rfl
  have hl : cleanName f.1 ++ [58, 32] ++ cleanValue f.2 = cleanName f.1 ++ 58 :: (32 :: cleanValue f.2) := by
    simp
  rw [hl]
  unfold parseField
  rw [splitFirst_app 58 _ _ h58]
  have ht : trimWS (32 :: cleanValue f.2) = cleanValue f.2 := by
    rw [trimWS_cons_ws 32 _ rfl]; unfold cleanValue; exact trimWS_trimWS _
  have htok : isToken (cleanName f.1) = true := by
    unfold isToken
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, List.all_eq_true]
    exact ⟨cleanName_ne_nil f.1, fun c hc => mem_cleanName f.1 c hc⟩
  have hval : validValue (cleanValue f.2) = true := List.all_eq_true.mpr (mem_cleanValue f.2)
  simp only [ht, htok, hval, Bool.and_self, ↓reduceIte]

end LeanNginx.Spec
