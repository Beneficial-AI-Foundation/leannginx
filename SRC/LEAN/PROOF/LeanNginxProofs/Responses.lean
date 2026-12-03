import SPEC.LeanNginxSpec.SPECS_FOR_HUMANS.Correctness.Responses
import PROOF.LeanNginx.SpecConfig
import PROOF.LeanNginx.SpecCore
import PROOF.LeanNginx.SpecServe
import PROOF.LeanNginx.SpecAuthRegex

/-!
# Proofs: Correctness, Responses

One theorem per spec of `SPECS_FOR_HUMANS/Correctness/Responses.lean`, with the spec's name and typed by
it. Each proof cites theorems of the specification suites (`PROOF/LeanNginx/Spec*.lean`).
-/

namespace LeanNginxProofs
open LeanNginx LeanNginx.Proofs

/-- Proof of the spec `LeanNginxSpec.R19_response_framing`. -/
theorem R19_response_framing : LeanNginxSpec.R19_response_framing := by
  unfold LeanNginxSpec.R19_response_framing
  exact
    ⟨fun head code pre ct body post hb => Spec.simpleWire_bodyless head code pre ct body post hb,
      fun head code pre ct body post hb => Spec.simpleWire_framed head code pre ct body post hb,
      fun mime size tag lm rr => Spec.rangeResponse_framed mime size tag lm rr,
      Spec.parseNat_decDigits_roundtrip,
      fun args c t h => Spec.parseReturn_code args c t h,
      fun h sv req v np o c hr => Spec.route_error_code h sv req v np o c hr⟩

/-- Proof of the spec `LeanNginxSpec.R21_not_modified`. -/
theorem R21_not_modified : LeanNginxSpec.R21_not_modified := by
  unfold LeanNginxSpec.R21_not_modified
  exact
    ⟨Spec.notModified_iff, Spec.etag_injective⟩

/-- Proof of the spec `LeanNginxSpec.R22_gzip`. -/
theorem R22_gzip : LeanNginxSpec.R22_gzip := by
  unfold LeanNginxSpec.R22_gzip
  exact
    ⟨fun data level maxOut h => Spec.gzip_roundtrip data level maxOut h,
      fun eff req mime size h => Spec.gzipApplies_requires eff req mime size h,
      fun hs i hi hg hr => Spec.acceptsGzip_refused hs i hi hg hr⟩

/-- Proof of the spec `LeanNginxSpec.R26_rfc_musts`. -/
theorem R26_rfc_musts : LeanNginxSpec.R26_rfc_musts := by
  unfold LeanNginxSpec.R26_rfc_musts
  exact
    ⟨Spec.wants100_only_http11, Spec.errorExtraHeaders_405, Spec.authChallenge_valid⟩

end LeanNginxProofs
