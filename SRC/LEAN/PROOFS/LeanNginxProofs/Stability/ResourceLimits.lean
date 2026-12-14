import LeanNginxSpec.SPECS_FOR_HUMANS.Stability.ResourceLimits
import LeanNginxProofs.SECONDARY_SPECS.ResourceLimits
/-!
# Proofs: Stability, Memory, time and rate limits

Each primary spec is proved from the proofs of the secondary specs it is made of.
-/

namespace LeanNginxProofs

theorem each_connection_uses_bounded_memory_and_time : LeanNginxSpec.each_connection_uses_bounded_memory_and_time := by
  unfold LeanNginxSpec.each_connection_uses_bounded_memory_and_time
  exact R42b_resource_bounds

theorem limit_req_holds_each_client_to_its_rate : LeanNginxSpec.limit_req_holds_each_client_to_its_rate := by
  unfold LeanNginxSpec.limit_req_holds_each_client_to_its_rate
  exact ⟨R55_limit_req,
    R67_limiter_io,
    R69_limit_req_evicts⟩

theorem limit_conn_caps_the_requests_in_progress : LeanNginxSpec.limit_conn_caps_the_requests_in_progress := by
  unfold LeanNginxSpec.limit_conn_caps_the_requests_in_progress
  exact ⟨R56_limit_conn,
    R67_limiter_io⟩

theorem limits_come_first_and_their_memory_is_fixed : LeanNginxSpec.limits_come_first_and_their_memory_is_fixed := by
  unfold LeanNginxSpec.limits_come_first_and_their_memory_is_fixed
  exact R57_limit_order_memory

end LeanNginxProofs
