import LeanNginxSpec.SECONDARY_SPECS.RequestSmuggling
import LeanNginx.Requirements
/-!
# Proofs of the secondary specs: RequestSmuggling

Each secondary spec is a requirement of `LeanNginx/Requirements.lean`, stated again in SPECS;
its proof is the requirement theorem (Lean checks that the statements agree).
-/

namespace LeanNginxProofs

theorem R1_request_head : LeanNginxSpec.R1_request_head :=
  LeanNginx.Requirements.R1_request_head

theorem R30_framing : LeanNginxSpec.R30_framing :=
  LeanNginx.Requirements.R30_framing

theorem R34_chunked_requests : LeanNginxSpec.R34_chunked_requests :=
  LeanNginx.Requirements.R34_chunked_requests

theorem R42a_connection_loop : LeanNginxSpec.R42a_connection_loop :=
  LeanNginx.Requirements.R42a_connection_loop

end LeanNginxProofs
