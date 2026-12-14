import LeanNginxSpec.SECONDARY_SPECS.VirtualHosts
import LeanNginx.Requirements
/-!
# Proofs of the secondary specs: VirtualHosts

Each secondary spec is a requirement of `LeanNginx/Requirements.lean`, stated again in SPECS;
its proof is the requirement theorem (Lean checks that the statements agree).
-/

namespace LeanNginxProofs

theorem R24_server_choice : LeanNginxSpec.R24_server_choice :=
  LeanNginx.Requirements.R24_server_choice

theorem R38_misdirected_and_small : LeanNginxSpec.R38_misdirected_and_small :=
  LeanNginx.Requirements.R38_misdirected_and_small

end LeanNginxProofs
