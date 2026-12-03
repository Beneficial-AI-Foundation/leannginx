import SPEC.LeanNginxSpec.SPECS_FOR_HUMANS.Security.RefusedDirectives
import PROOF.LeanNginx.SpecConfig
import PROOF.LeanNginx.SpecCore
import PROOF.LeanNginx.SpecServe
import PROOF.LeanNginx.SpecAuthRegex

/-!
# Proofs: Security, Refused directives

One theorem per spec of `SPECS_FOR_HUMANS/Security/RefusedDirectives.lean`, with the spec's name and typed by
it. Each proof cites theorems of the specification suites (`PROOF/LeanNginx/Spec*.lean`).
-/

namespace LeanNginxProofs
open LeanNginx LeanNginx.Proofs
open LeanNginx.Spec (securityNames)

/-- Proof of the spec `LeanNginxSpec.R28_closed_world`. -/
theorem R28_closed_world : LeanNginxSpec.R28_closed_world := by
  unfold LeanNginxSpec.R28_closed_world
  exact
    ⟨Spec.elabConfig_closed_world, Spec.securityNames_not_ignored, Spec.classify_security,
      fun ds hd hb sb lb sd ld c h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 =>
        Spec.elabConfig_rejects_security_in_location ds hd hb sb lb sd ld c h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11,
      Spec.elabConfig_headers_ok⟩

end LeanNginxProofs
