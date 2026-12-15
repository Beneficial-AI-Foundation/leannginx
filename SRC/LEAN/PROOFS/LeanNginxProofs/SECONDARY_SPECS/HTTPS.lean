import LeanNginxSpec.SECONDARY_SPECS.HTTPS
import LeanNginx.Requirements
/-!
# Proofs of the secondary specs: HTTPS

Each secondary spec is a requirement of `LeanNginx/Requirements.lean`, stated again in SPECS;
its proof is the requirement theorem (Lean checks that the statements agree).
-/

namespace LeanNginxProofs

theorem R64_tls_records : LeanNginxSpec.R64_tls_records :=
  LeanNginx.Requirements.R64_tls_records

theorem R73_tls_wire : LeanNginxSpec.R73_tls_wire :=
  LeanNginx.Requirements.R73_tls_wire

theorem R76_cert_local_address : LeanNginxSpec.R76_cert_local_address :=
  LeanNginx.Requirements.R76_cert_local_address

end LeanNginxProofs
