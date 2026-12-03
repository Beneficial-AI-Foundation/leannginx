import SPEC.LeanNginxSpec.SPECS_FOR_HUMANS.Security.HeaderInjection
import PROOF.LeanNginx.SpecConfig
import PROOF.LeanNginx.SpecCore
import PROOF.LeanNginx.SpecServe
import PROOF.LeanNginx.SpecAuthRegex

/-!
# Proofs: Security, Header injection

One theorem per spec of `SPECS_FOR_HUMANS/Security/HeaderInjection.lean`, with the spec's name and typed by
it. Each proof cites theorems of the specification suites (`PROOF/LeanNginx/Spec*.lean`).
-/

namespace LeanNginxProofs
open LeanNginx LeanNginx.Proofs

/-- Proof of the spec `LeanNginxSpec.R2_request_values_inert`. -/
theorem R2_request_values_inert : LeanNginxSpec.R2_request_values_inert := by
  unfold LeanNginxSpec.R2_request_values_inert
  intro head r h
  exact
    ⟨Spec.parseRequest_values_no_crlf head r h, Spec.parseRequest_host_safe head r h,
      fun q hq => Spec.parseRequest_query_ok head r q h hq⟩

/-- Proof of the spec `LeanNginxSpec.R18_no_response_splitting`. -/
theorem R18_no_response_splitting : LeanNginxSpec.R18_no_response_splitting := by
  unfold LeanNginxSpec.R18_no_response_splitting
  intro code hs
  exact
    ⟨Spec.renderHead_lines code hs, Spec.renderHead_names_safe, Spec.renderHead_values_safe⟩

end LeanNginxProofs
