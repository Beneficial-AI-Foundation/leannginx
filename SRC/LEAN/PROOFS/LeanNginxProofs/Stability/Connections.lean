import LeanNginxSpec.SPECS_FOR_HUMANS.Stability.Connections
import LeanNginxProofs.SECONDARY_SPECS.Connections
import LeanNginxProofs.SECONDARY_SPECS.ReverseProxy
import LeanNginxProofs.SECONDARY_SPECS.ServingFiles
/-!
# Proofs: Stability, Connections

Each primary spec is proved from the proofs of the secondary specs it is made of.
-/

namespace LeanNginxProofs

theorem connections_follow_the_proved_decisions : LeanNginxSpec.connections_follow_the_proved_decisions := by
  unfold LeanNginxSpec.connections_follow_the_proved_decisions
  exact ⟨R43_whole_connection,
    R63_continue_first,
    R77_dispatch,
    R44_file_bytes,
    R45_proxy_exchange⟩

theorem a_relayed_answer_cannot_confuse_the_client_connection : LeanNginxSpec.a_relayed_answer_cannot_confuse_the_client_connection := by
  unfold LeanNginxSpec.a_relayed_answer_cannot_confuse_the_client_connection
  exact ⟨R42c_proxy_relay,
    R45_proxy_exchange,
    R48_proxy_http11⟩

theorem unusable_request_lines_are_refused_at_once : LeanNginxSpec.unusable_request_lines_are_refused_at_once := by
  unfold LeanNginxSpec.unusable_request_lines_are_refused_at_once
  exact R41_request_line_and_method

end LeanNginxProofs
