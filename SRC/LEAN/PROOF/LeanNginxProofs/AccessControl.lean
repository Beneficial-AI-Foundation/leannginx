import SPEC.LeanNginxSpec.SPECS_FOR_HUMANS.Security.AccessControl
import PROOF.LeanNginx.SpecConfig
import PROOF.LeanNginx.SpecCore
import PROOF.LeanNginx.SpecServe
import PROOF.LeanNginx.SpecAuthRegex

/-!
# Proofs: Security, Access control

One theorem per spec of `SPECS_FOR_HUMANS/Security/AccessControl.lean`, with the spec's name and typed by
it. Each proof cites theorems of the specification suites (`PROOF/LeanNginx/Spec*.lean`).
-/

namespace LeanNginxProofs
open LeanNginx LeanNginx.Proofs

/-- Proof of the spec `LeanNginxSpec.R29_end_to_end`. -/
theorem R29_end_to_end : LeanNginxSpec.R29_end_to_end := by
  unfold LeanNginxSpec.R29_end_to_end
  intro h port req vars users o
  exact
    ⟨fun p size mtime eff err hr =>
        Spec.serveRequest_file_authorized h port req vars users o p size mtime eff err hr,
      fun a hs => Spec.serveRequest_content_authorized h port req vars users o a hs,
      Spec.serveRequest_confined h port req vars users,
      fun c np q m e => Spec.serveLoop_exhausted c np q m e⟩

/-- Proof of the spec `LeanNginxSpec.R14_file_authorized`. -/
theorem R14_file_authorized : LeanNginxSpec.R14_file_authorized := by
  unfold LeanNginxSpec.R14_file_authorized
  intro h sv req v np users authz o p size mtime hr
  exact
    Spec.routeAuth_file_authorized h sv req v np users authz o p size mtime hr

/-- Proof of the spec `LeanNginxSpec.R15_content_authorized`. -/
theorem R15_content_authorized : LeanNginxSpec.R15_content_authorized := by
  unfold LeanNginxSpec.R15_content_authorized
  intro h sv req v np users authz o hc
  exact
    Spec.routeAuth_content_authorized h sv req v np users authz o hc

/-- Proof of the spec `LeanNginxSpec.R16_basic_auth`. -/
theorem R16_basic_auth : LeanNginxSpec.R16_basic_auth := by
  unfold LeanNginxSpec.R16_basic_auth
  exact
    ⟨Spec.basicOk_exact, Spec.parseCrypt5_glibc_bounds, Spec.verifyCrypt_refuses_unparsed,
      Spec.verifyCrypt_drepper_rounds1000,
      fun h pw hl => Spec.verifyCrypt_long_password h pw hl,
      fun pw hl => Spec.cryptWork_bounded pw hl⟩

end LeanNginxProofs
