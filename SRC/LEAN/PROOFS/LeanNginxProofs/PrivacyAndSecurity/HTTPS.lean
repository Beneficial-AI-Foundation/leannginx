import LeanNginxSpec.SPECS_FOR_HUMANS.«Privacy & Security».HTTPS
import LeanNginxProofs.SECONDARY_SPECS.HTTPS
/-!
# Proofs: Privacy & Security, HTTPS connections

Each primary spec is proved from the proofs of the secondary specs it is made of.
-/

namespace LeanNginxProofs

theorem https_carries_only_encrypted_http_and_ends_cleanly : LeanNginxSpec.https_carries_only_encrypted_http_and_ends_cleanly := by
  unfold LeanNginxSpec.https_carries_only_encrypted_http_and_ends_cleanly
  exact ⟨R64_tls_records,
    R73_tls_wire⟩

theorem certificates_come_only_from_the_connections_address :
    LeanNginxSpec.certificates_come_only_from_the_connections_address := by
  unfold LeanNginxSpec.certificates_come_only_from_the_connections_address
  exact R76_cert_local_address

end LeanNginxProofs
