import LeanNginxSpec.SECONDARY_SPECS.ResourceLimits
import LeanNginx.Requirements
/-!
# Proofs of the secondary specs: ResourceLimits

Each secondary spec is a requirement of `LeanNginx/Requirements.lean`, stated again in SPECS;
its proof is the requirement theorem (Lean checks that the statements agree).
-/

namespace LeanNginxProofs

theorem R42b_resource_bounds : LeanNginxSpec.R42b_resource_bounds :=
  LeanNginx.Requirements.R42b_resource_bounds

theorem R55_limit_req : LeanNginxSpec.R55_limit_req :=
  LeanNginx.Requirements.R55_limit_req

theorem R56_limit_conn : LeanNginxSpec.R56_limit_conn :=
  LeanNginx.Requirements.R56_limit_conn

theorem R57_limit_order_memory : LeanNginxSpec.R57_limit_order_memory :=
  LeanNginx.Requirements.R57_limit_order_memory

theorem R67_limiter_io : LeanNginxSpec.R67_limiter_io :=
  LeanNginx.Requirements.R67_limiter_io

theorem R69_limit_req_evicts : LeanNginxSpec.R69_limit_req_evicts :=
  LeanNginx.Requirements.R69_limit_req_evicts

end LeanNginxProofs
