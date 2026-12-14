import LeanNginxSpec.SPECS_FOR_HUMANS.Correctness.Responses
import LeanNginxProofs.SECONDARY_SPECS.Responses
/-!
# Proofs: Correctness, Responses

Each primary spec is proved from the proofs of the secondary specs it is made of.
-/

namespace LeanNginxProofs

theorem every_response_says_where_it_ends : LeanNginxSpec.every_response_says_where_it_ends := by
  unfold LeanNginxSpec.every_response_says_where_it_ends
  exact ⟨R19_response_framing,
    R26_rfc_musts,
    R40c_generated_heads,
    R51_nginx_compat⟩

theorem every_401_asks_for_a_password : LeanNginxSpec.every_401_asks_for_a_password := by
  unfold LeanNginxSpec.every_401_asks_for_a_password
  exact R72_no_bare_401

end LeanNginxProofs
