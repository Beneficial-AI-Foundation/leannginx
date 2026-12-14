import LeanNginx.Bytes
/-!
# Vocabulary of `LeanNginx.SpecGrammar`

Definitions the requirements and specs are stated in, moved unchanged from
`SRC/LEAN/PROOFS/LeanNginx/SpecGrammar.lean` (which imports this module and proves
their properties). Definitions only: SPECS imports CODE and nothing from PROOFS.
-/

namespace LeanNginx.Spec
open LeanNginx

/-- RFC 9110 §5.6.2 `tchar`. -/
def TCharRfc (c : UInt8) : Prop :=
  (0x30 ≤ c ∧ c ≤ 0x39) ∨ (0x41 ≤ c ∧ c ≤ 0x5A) ∨ (0x61 ≤ c ∧ c ≤ 0x7A) ∨
    c ∈ ([0x21, 0x23, 0x24, 0x25, 0x26, 0x27, 0x2A, 0x2B, 0x2D, 0x2E, 0x5E, 0x5F, 0x60, 0x7C,
      0x7E] : List UInt8)

/-- RFC 9110 §5.6.2 `token`: one or more `tchar`. -/
def TokenRfc (b : Bytes) : Prop := b ≠ [] ∧ ∀ c ∈ b, TCharRfc c

/-- RFC 9110 §5.5 `field-vchar`: `VCHAR` or `obs-text`. -/
def FieldVCharRfc (c : UInt8) : Prop := (0x21 ≤ c ∧ c ≤ 0x7E) ∨ 0x80 ≤ c

/-- RFC 9110 §5.5 `field-value = *field-content`: `field-vchar`, SP and HTAB, neither starting
nor ending with SP or HTAB. -/
def FieldValueRfc (v : Bytes) : Prop :=
  (∀ c ∈ v, FieldVCharRfc c ∨ c = 0x20 ∨ c = 0x09) ∧
  (∀ c, v.head? = some c → FieldVCharRfc c) ∧ (∀ c, v.getLast? = some c → FieldVCharRfc c)

/-- RFC 9112 §5 `field-line` followed by its CRLF, with the OWS the server writes (one SP before
the value, none after). -/
def FieldLineRfc (l : Bytes) : Prop :=
  ∃ n v, l = n ++ [0x3A, 0x20] ++ v ++ [0x0D, 0x0A] ∧ TokenRfc n ∧ FieldValueRfc v

end LeanNginx.Spec
