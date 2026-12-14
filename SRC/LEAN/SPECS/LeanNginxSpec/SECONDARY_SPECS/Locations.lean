import LeanNginxSpec.Vocabulary
/-!
# Secondary specs: Locations

The requirements these primary specs are made of, each stated in full as a `def … : Prop`
with its requirement text (sentence, details, source). The statements are those of
`SRC/LEAN/PROOFS/LeanNginx/Requirements.lean`; the proof of each spec, under the same name in
`SRC/LEAN/PROOFS/LeanNginxProofs/SECONDARY_SPECS/Locations.lean`, is that theorem, so Lean checks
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
**R4. The location is chosen exactly as nginx documents it.** For every list of locations and
every URI, the choice *is* `nginxSelect`, nginx's search written step by step from its
documentation: an exact `=` match ends the search; otherwise the longest matching prefix is
remembered, and used at once if it is `^~`; otherwise the first regex location in configuration
order that matches is used, else the remembered prefix. In particular the chosen location is a
configured one and matches the URI; a chosen prefix location has no longer matching prefix; a
chosen regex location is the first matching one; a plain prefix is chosen only when no regex
location matches; a `^~` longest prefix wins whatever regexes match; and some location is chosen
whenever one matches. Which location is chosen decides which `auth_basic`, `allow`/`deny` and
directory apply, so this order is a security property (R15 says what `nginx -t` checks about it).
Source: nginx documentation, `location`.
-/
def R4_location_order : Prop :=
  ∀ (locs : List Location) (uri : Bytes),
    (∀ l, selectLocation locs uri = some l →
      l ∈ locs ∧ matchesLoc l uri = true ∧
      (isPrefixLoc l = true → ∀ l' ∈ locs, isPrefixLoc l' = true → isPrefixB l'.uri uri = true →
        l'.uri.length ≤ l.uri.length) ∧
      (∀ re, l.kind = .regex re → locs.find? (regexHit uri) = some l) ∧
      (l.kind = .pre → locs.find? (regexHit uri) = none)) ∧
    (∀ p ∈ locs, p.kind = .noRegex → isPrefixB p.uri uri = true →
      (∀ l ∈ locs, ¬ (l.kind = .exact ∧ l.uri = uri)) →
      (∀ l ∈ locs, isPrefixLoc l = true → isPrefixB l.uri uri = true →
        l = p ∨ l.uri.length < p.uri.length) →
      selectLocation locs uri = some p) ∧
    (∀ l ∈ locs, matchesLoc l uri = true → ∃ l', selectLocation locs uri = some l') ∧
    selectLocation locs uri = nginxSelect locs uri

/--SECONDARY SPEC
**R5. An exact location always wins.** If a `location = /uri` equals the URI, an exact
location for that URI is chosen, whatever else is configured (the first step of `nginxSelect`,
R4).
Source: nginx documentation, `location`.
-/
def R5_exact_location_wins : Prop :=
  ∀ (locs : List Location) (uri : Bytes) (he : ∃ l ∈ locs, l.kind = .exact ∧ l.uri = uri),
    ∃ l, selectLocation locs uri = some l ∧ l.kind = .exact ∧ l.uri = uri

end LeanNginxSpec
