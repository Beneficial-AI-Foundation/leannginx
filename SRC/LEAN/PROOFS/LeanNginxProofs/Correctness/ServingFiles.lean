import LeanNginxSpec.SPECS_FOR_HUMANS.Correctness.ServingFiles
import LeanNginxProofs.SECONDARY_SPECS.ServingFiles
/-!
# Proofs: Correctness, Serving files

Each primary spec is proved from the proofs of the secondary specs it is made of.
-/

namespace LeanNginxProofs

theorem root_alias_try_files_and_index_serve_the_named_file : LeanNginxSpec.root_alias_try_files_and_index_serve_the_named_file := by
  unfold LeanNginxSpec.root_alias_try_files_and_index_serve_the_named_file
  exact ⟨R9_root_serves_named_file,
    R10_alias_replaces_prefix,
    R12_try_files_uri,
    R58_absolute_index⟩

theorem ranges_send_exactly_the_requested_bytes : LeanNginxSpec.ranges_send_exactly_the_requested_bytes := by
  unfold LeanNginxSpec.ranges_send_exactly_the_requested_bytes
  exact ⟨R20_ranges_in_file,
    R44_file_bytes,
    R50_ranges_multipart⟩

theorem gzip_is_used_only_when_allowed : LeanNginxSpec.gzip_is_used_only_when_allowed := by
  unfold LeanNginxSpec.gzip_is_used_only_when_allowed
  exact R22_gzip_choice

end LeanNginxProofs
