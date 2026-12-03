import SPEC.LeanNginxSpec.SPECS_FOR_HUMANS.Security.OpenRedirects
import PROOF.LeanNginx.SpecConfig
import PROOF.LeanNginx.SpecCore
import PROOF.LeanNginx.SpecServe
import PROOF.LeanNginx.SpecAuthRegex

/-!
# Proofs: Security, Open redirects

One theorem per spec of `SPECS_FOR_HUMANS/Security/OpenRedirects.lean`, with the spec's name and typed by
it. Each proof cites theorems of the specification suites (`PROOF/LeanNginx/Spec*.lean`).
-/

namespace LeanNginxProofs
open LeanNginx LeanNginx.Proofs

/-- Proof of the spec `LeanNginxSpec.R33_redirects`. -/
theorem R33_redirects : LeanNginxSpec.R33_redirects := by
  unfold LeanNginxSpec.R33_redirects
  exact
    ⟨fun h sv req v np o c loc hr => Spec.route_redirect_origin h sv req v np o c loc hr,
      Spec.hopOf_redirect_location⟩

/-- Proof of the spec `LeanNginxSpec.R25_server_name_from_config`. -/
theorem R25_server_name_from_config : LeanNginxSpec.R25_server_name_from_config := by
  unfold LeanNginxSpec.R25_server_name_from_config
  exact
    ⟨Spec.lookup_server_name, fun v => by simp [Vars.lookup],
      fun head r h => Spec.parseRequest_originTarget_rooted head r h⟩

end LeanNginxProofs
