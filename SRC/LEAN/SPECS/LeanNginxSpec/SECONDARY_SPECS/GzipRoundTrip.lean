import LeanNginxSpec.Vocabulary
import Zip.Spec.GzipCorrect
/-!
# Secondary specs: GzipRoundTrip

The requirements these primary specs are made of, each stated in full as a `def … : Prop`
with its requirement text (sentence, details, source). The statements are those of
`SRC/LEAN/PROOFS/LeanNginx/Requirements.lean`; the proof of each spec, under the same name in
`SRC/LEAN/PROOFS/LeanNginxProofs/SECONDARY_SPECS/GzipRoundTrip.lean`, is that theorem, so Lean checks
on every build that the two statements are the same.

R22 is stated with lean-zip's `GzipDecode.decompressSingle`, which lean-zip defines in its
spec module `Zip.Spec.GzipCorrect` (hence the import), and its proof uses lean-zip's
`bv_decide` proofs, which trust Lean's compiled LRAT checker. It is therefore a secondary
spec only; the primary spec about gzip is `gzip_is_used_only_when_allowed`, made of
`R22_gzip_choice` (R22 without the round trip).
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
**R22. gzip is lossless and only used when it may be.** Decompressing what the gzip encoder
produces gives back the original bytes, for every input and level. A gzip encoding is chosen only
when the client accepts gzip, did not ask for a range, `gzip on` is in effect and the file is at
most `gzipMaxSize` (bounded memory). A client that lists `gzip;q=0` never gets gzip, whatever
else it lists (`*` stands only for codings not named).
Source: RFC 1952; RFC 9110 §8.4, §12.5.3; nginx `gzip`.
-/
def R22_gzip : Prop :=
    (∀ (data : ByteArray) (level : UInt8) (maxOut : Nat), data.size ≤ maxOut →
      Zip.Native.GzipDecode.decompressSingle (Zip.Native.GzipEncode.compress data level) maxOut =
        .ok data) ∧
    (∀ eff req mime size, gzipApplies eff req mime size = true →
      acceptsGzip req.headers = true ∧ header? req.headers b!"range" = none ∧
        eff.gzip = some true ∧ size ≤ gzipMaxSize) ∧
    (∀ hs, ∀ i ∈ aeItems hs, i.1 = b!"gzip" → aeRefused i.2 = true → acceptsGzip hs = false)

end LeanNginxSpec
