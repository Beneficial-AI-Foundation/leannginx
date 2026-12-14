import LeanNginxSpec.SPECS_FOR_HUMANS.Correctness.VirtualHosts
import LeanNginxProofs.SECONDARY_SPECS.VirtualHosts
/-!
# Proofs: Correctness, Choosing the server

Each primary spec is proved from the proofs of the secondary specs it is made of.
-/

namespace LeanNginxProofs

theorem the_server_block_is_chosen_as_nginx_does : LeanNginxSpec.the_server_block_is_chosen_as_nginx_does := by
  unfold LeanNginxSpec.the_server_block_is_chosen_as_nginx_does
  exact ⟨R24_server_choice,
    R38_misdirected_and_small⟩

end LeanNginxProofs
