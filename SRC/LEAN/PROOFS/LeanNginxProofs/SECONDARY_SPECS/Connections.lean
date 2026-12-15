import LeanNginxSpec.SECONDARY_SPECS.Connections
import LeanNginx.Requirements
/-!
# Proofs of the secondary specs: Connections

Each secondary spec is a requirement of `LeanNginx/Requirements.lean`, stated again in SPECS;
its proof is the requirement theorem (Lean checks that the statements agree).
-/

namespace LeanNginxProofs

theorem R41_request_line_and_method : LeanNginxSpec.R41_request_line_and_method :=
  LeanNginx.Requirements.R41_request_line_and_method

theorem R43_whole_connection : LeanNginxSpec.R43_whole_connection :=
  LeanNginx.Requirements.R43_whole_connection

theorem R63_continue_first : LeanNginxSpec.R63_continue_first :=
  LeanNginx.Requirements.R63_continue_first

theorem R77_dispatch : LeanNginxSpec.R77_dispatch :=
  LeanNginx.Requirements.R77_dispatch

end LeanNginxProofs
