import SPEC.LeanNginxSpec.Vocabulary

/-!
# Security: Listing pages

Listing pages: a generated directory listing cannot carry markup or links from file names.
-/

set_option linter.unusedVariables false

namespace LeanNginxSpec
open LeanNginx LeanNginx.Proofs

/--PRIMARY SPEC
A directory listing page is fixed markup around the escaped path and rows, each for an entry whose
name does not start with '.'. Shown names cannot contain '<', '>' or double quotes, and each link
stays inside its quotes and is a plain name inside the listed directory (no ':' and no '/' except a
final one), so a file called 'javascript:alert(1)' or '//evil' stays a file name.

**R23. Directory listings cannot inject markup or point elsewhere.** The page is fixed markup
around the HTML-escaped `$uri` and one row per entry not starting with `.`; a row is
`<a href="LINK">NAME</a>` and then bytes without `"`, `&`, `<`, `>`. File names are HTML-escaped
(no `<`, `>`, `"`); every link stays inside its attribute (no `"`, `&`, `<`, `>`) and is a relative
path inside the listed directory (no `:` and no `/` before the directory slash), so a file called
`javascript:alert(1)` or `//evil` stays a file name.
Source: CWE-79; RFC 3986 §4.2; nginx `autoindex`. -/
def R23_listing_inert : Prop :=
    (∀ b, ∀ c ∈ htmlEscape b, c ≠ 60 ∧ c ≠ 62 ∧ c ≠ 34) ∧
    (∀ e : Entry, ∃ seg, (∀ c ∈ seg, c ≠ 58 ∧ c ≠ 47) ∧
      (autoindexHref e = seg ∨ autoindexHref e = seg ++ [47])) ∧
    (∀ e : Entry, ∀ c ∈ autoindexHref e, c ≠ 34 ∧ c ≠ 38 ∧ c ≠ 60 ∧ c ≠ 62) ∧
    (∀ (uri : Bytes) (es : List Entry), ∃ rows : List Bytes,
      autoindexPage uri es =
        b!"<html>\r\n<head><title>" ++ b!"Index of " ++ htmlEscape uri ++
          b!"</title></head>\r\n<body>\r\n<h1>" ++ b!"Index of " ++ htmlEscape uri ++
          b!"</h1><hr><pre><a href=\"../\">../</a>\r\n" ++ rows.flatten ++
          b!"</pre><hr></body>\r\n</html>\r\n" ∧
      ∀ row ∈ rows, ∃ e ∈ es, e.name.head? ≠ some 46 ∧ ∃ shown tail,
        row = b!"<a href=\"" ++ autoindexHref e ++ b!"\">" ++ htmlEscape shown ++ b!"</a>" ++ tail ∧
        ∀ c ∈ tail, c ≠ 34 ∧ c ≠ 38 ∧ c ≠ 60 ∧ c ≠ 62)

end LeanNginxSpec
