import SPEC.LeanNginxSpec.Vocabulary

/-!
# Stability: Bounds

Bounds: reads stay inside the file.
-/

set_option linter.unusedVariables false

namespace LeanNginxSpec
open LeanNginx LeanNginx.Proofs

/--PRIMARY SPEC
Whatever range and conditional headers a client sends, the part of a file a response sends lies
within the file, and its Content-Length is that part's length. A 206 Partial Content response sends
bytes a to b of the file (with a ≤ b < file size) and says so in 'Content-Range: bytes a-b/size'.

**R20. A file response never reads outside the file, and a 206 says what it carries.**
Whatever `Range`, `If-Range` and conditional headers the client sends, the byte range a file
response sends lies within the file, and its `Content-Length` is that range's length. A 206 sends
bytes `a` to `b` of the file (`a ≤ b < size`) and says so in `Content-Range: bytes a-b/size`.
Source: RFC 9110 §14.4, §15.3.7; CWE-125. primary-spec -/
def R20_ranges_in_file : Prop :=
  ∀ (req : Request) (mime : Bytes) (size : Nat) (mtime : Int),
    (∀ off len, (fileResponse req mime size mtime).body = some (off, len) →
      off + len ≤ size ∧
        (b!"Content-Length", decDigits len) ∈ (fileResponse req mime size mtime).headers) ∧
    ((fileResponse req mime size mtime).status = 206 →
      ∃ a b, a ≤ b ∧ b < size ∧ (fileResponse req mime size mtime).body = some (a, b + 1 - a) ∧
        (b!"Content-Range",
            b!"bytes " ++ decDigits a ++ [45] ++ decDigits b ++ [47] ++ decDigits size) ∈
          (fileResponse req mime size mtime).headers)

end LeanNginxSpec
