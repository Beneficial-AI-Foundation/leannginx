import LeanNginxSpec.SECONDARY_SPECS.Responses
import LeanNginx.Requirements
/-!
# Proofs of the secondary specs: Responses

Each secondary spec is a requirement of `LeanNginx/Requirements.lean`, stated again in SPECS;
its proof is the requirement theorem (Lean checks that the statements agree).
-/

namespace LeanNginxProofs

theorem R19_response_framing : LeanNginxSpec.R19_response_framing :=
  LeanNginx.Requirements.R19_response_framing

theorem R26_rfc_musts : LeanNginxSpec.R26_rfc_musts :=
  LeanNginx.Requirements.R26_rfc_musts

theorem R40c_generated_heads : LeanNginxSpec.R40c_generated_heads :=
  LeanNginx.Requirements.R40c_generated_heads

theorem R51_nginx_compat : LeanNginxSpec.R51_nginx_compat :=
  LeanNginx.Requirements.R51_nginx_compat

theorem R72_no_bare_401 : LeanNginxSpec.R72_no_bare_401 :=
  LeanNginx.Requirements.R72_no_bare_401

end LeanNginxProofs
