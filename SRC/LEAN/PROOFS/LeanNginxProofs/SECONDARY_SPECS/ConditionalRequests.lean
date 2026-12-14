import LeanNginxSpec.SECONDARY_SPECS.ConditionalRequests
import LeanNginx.Requirements
/-!
# Proofs of the secondary specs: ConditionalRequests

Each secondary spec is a requirement of `LeanNginx/Requirements.lean`, stated again in SPECS;
its proof is the requirement theorem (Lean checks that the statements agree).
-/

namespace LeanNginxProofs

theorem R21_not_modified : LeanNginxSpec.R21_not_modified :=
  LeanNginx.Requirements.R21_not_modified

theorem R37_preconditions : LeanNginxSpec.R37_preconditions :=
  LeanNginx.Requirements.R37_preconditions

theorem R47_rfc_musts : LeanNginxSpec.R47_rfc_musts :=
  LeanNginx.Requirements.R47_rfc_musts

theorem R49_dates_and_tags : LeanNginxSpec.R49_dates_and_tags :=
  LeanNginx.Requirements.R49_dates_and_tags

theorem R71_rfc_round3 : LeanNginxSpec.R71_rfc_round3 :=
  LeanNginx.Requirements.R71_rfc_round3

end LeanNginxProofs
