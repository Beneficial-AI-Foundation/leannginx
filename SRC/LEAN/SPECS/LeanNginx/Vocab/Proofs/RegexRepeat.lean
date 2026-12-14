import LeanNginx.Bytes
/-!
# Vocabulary of `LeanNginx.Proofs.RegexRepeat`

Definitions the requirements and specs are stated in, moved unchanged from
`SRC/LEAN/PROOFS/LeanNginx/Proofs/RegexRepeat.lean` (which imports this module and proves
their properties). Definitions only: SPECS imports CODE and nothing from PROOFS.
-/

namespace LeanNginx.Proofs
set_option linter.unusedSimpArgs false
open LeanNginx

/-- The POSIX classes, each with its ASCII definition (PCRE2 without UCP). -/
def posixSpec (name : Bytes) (x : UInt8) : Bool :=
  if name == b!"alpha" then isAlpha x
  else if name == b!"digit" then isDigit x
  else if name == b!"alnum" then isAlpha x || isDigit x
  else if name == b!"upper" then isUpper x
  else if name == b!"lower" then isLowerA x
  else if name == b!"space" then x == 32 || (9 ≤ x && x ≤ 13)
  else if name == b!"blank" then x == 32 || x == 9
  else if name == b!"punct" then 33 ≤ x && x ≤ 126 && !(isAlpha x || isDigit x)
  else if name == b!"xdigit" then isDigit x || (65 ≤ x && x ≤ 70) || (97 ≤ x && x ≤ 102)
  else if name == b!"word" then isAlpha x || isDigit x || x == 95
  else if name == b!"cntrl" then x < 32 || x == 127
  else if name == b!"graph" then 33 ≤ x && x ≤ 126
  else if name == b!"print" then 32 ≤ x && x ≤ 126
  else if name == b!"ascii" then x < 128
  else false

def posixNames : List Bytes :=
  [b!"alpha", b!"digit", b!"alnum", b!"upper", b!"lower", b!"space", b!"blank", b!"punct",
   b!"xdigit", b!"word", b!"cntrl", b!"graph", b!"print", b!"ascii"]

end LeanNginx.Proofs
