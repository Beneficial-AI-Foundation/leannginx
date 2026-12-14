import LeanNginxSpec.Vocabulary
/-!
# Secondary specs: DirectoryListings

The requirements these primary specs are made of, each stated in full as a `def … : Prop`
with its requirement text (sentence, details, source). The statements are those of
`SRC/LEAN/PROOFS/LeanNginx/Requirements.lean`; the proof of each spec, under the same name in
`SRC/LEAN/PROOFS/LeanNginxProofs/SECONDARY_SPECS/DirectoryListings.lean`, is that theorem, so Lean checks
on every build that the two statements are the same.
-/

set_option linter.unusedVariables false

namespace LeanNginxSpec
open LeanNginx LeanNginx.Proofs
open LeanNginx.Spec (securityNames)
open LeanNginx.Spec (rfcFileAnswer rfcStep3 rfcStep4 rfcStep5)
open LeanNginx.Spec (nginxSelect)
open LeanNginx.Model (Sat World Snap mops clientLink mAccept mLink run Chan Ev Rx)
open LeanNginx.Spec (ConnTrace PlainOnTls Clean txData ProxyTrace ProxyOnTrace reqBytes)
open LeanNginx.Spec (Exchange continueEv rxData tlsPlan closeNotify)
open LeanNginx.Spec (argOf LocHeadText hackmeConf serverView ImfFixdate)
open LeanNginx.Spec (Unsupported)
open LeanNginx.Spec (FieldLineRfc TokenRfc FieldValueRfc TCharRfc FieldVCharRfc)
open LeanNginx.Spec (LimLog FreeLog pauseLog limTransRun)
open LeanNginx.Spec (WRec wireOf appData IsKU linkProg)

/--SECONDARY SPEC
**R11. No directory listing unless it is switched on.** If the answer is a directory
listing, `autoindex on` is in effect for the location that handled the request.
Source: nginx documentation, `autoindex`; CWE-548.
-/
def R11_listing_only_if_enabled : Prop :=
  ∀ (h : HttpConf) (sv : Server) (req : Request) (v : Vars) (np : NPath) (o : Bytes → Option Kind)
     (p : Bytes) (hr : (route h sv req v np).run o = .autoindex p),
    let l := (selectLocation sv.locations np.uri).getD defaultLocation
    (effective h sv l).autoindex = some true

/--SECONDARY SPEC
**R23. Directory listings cannot inject markup or point elsewhere.** The page is fixed markup
around the HTML-escaped `$uri` and one row per entry not starting with `.`; a row is
`<a href="LINK">NAME</a>` and then bytes without `"`, `&`, `<`, `>`. File names are HTML-escaped
(no `<`, `>`, `"`); every link stays inside its attribute (no `"`, `&`, `<`, `>`) and is a relative
path inside the listed directory (no `:` and no `/` before the directory slash), so a file called
`javascript:alert(1)` or `//evil` stays a file name.
Source: CWE-79; RFC 3986 §4.2; nginx `autoindex`.
-/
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
