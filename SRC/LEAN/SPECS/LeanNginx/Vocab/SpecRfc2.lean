import LeanNginx.Bytes
/-!
# Vocabulary of `LeanNginx.SpecRfc2`

Definitions the requirements and specs are stated in, moved unchanged from
`SRC/LEAN/PROOFS/LeanNginx/SpecRfc2.lean` (which imports this module and proves
their properties). Definitions only: SPECS imports CODE and nothing from PROOFS.
-/

namespace LeanNginx.Spec
open LeanNginx

/-- `DIGIT` (RFC 5234): `0`–`9`. -/
def DigitB (c : UInt8) : Prop := 48 ≤ c.toNat ∧ c.toNat ≤ 57

/-- `n` digits. -/
def NDigits (n : Nat) (b : Bytes) : Prop := b.length = n ∧ ∀ c ∈ b, DigitB c

/-- `day-name` of RFC 9110 §5.6.7. -/
def imfDayNames : List Bytes := [b!"Mon", b!"Tue", b!"Wed", b!"Thu", b!"Fri", b!"Sat", b!"Sun"]

/-- `month` of RFC 9110 §5.6.7. -/
def imfMonths : List Bytes :=
  [b!"Jan", b!"Feb", b!"Mar", b!"Apr", b!"May", b!"Jun", b!"Jul", b!"Aug", b!"Sep", b!"Oct",
   b!"Nov", b!"Dec"]

/-- RFC 9110 §5.6.7:
`IMF-fixdate = day-name "," SP date1 SP time-of-day SP GMT`,
`date1 = day SP month SP year` (`day = 2DIGIT`, `year = 4DIGIT`),
`time-of-day = hour ":" minute ":" second` (each `2DIGIT`), `GMT = %s"GMT"`. -/
def ImfFixdate (b : Bytes) : Prop :=
  ∃ dn dd mo yy hh mi ss, dn ∈ imfDayNames ∧ NDigits 2 dd ∧ mo ∈ imfMonths ∧ NDigits 4 yy ∧
    NDigits 2 hh ∧ NDigits 2 mi ∧ NDigits 2 ss ∧
    b = dn ++ b!"," ++ [32] ++ dd ++ [32] ++ mo ++ [32] ++ yy ++ [32] ++ hh ++ b!":" ++ mi ++
      b!":" ++ ss ++ [32] ++ b!"GMT"

end LeanNginx.Spec
