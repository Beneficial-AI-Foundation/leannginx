import LeanNginxSpec.SECONDARY_SPECS.ServingFiles
import LeanNginx.Requirements
/-!
# Proofs of the secondary specs: ServingFiles

Each secondary spec is a requirement of `LeanNginx/Requirements.lean`, stated again in SPECS;
its proof is the requirement theorem (Lean checks that the statements agree).
-/

namespace LeanNginxProofs

theorem R9_root_serves_named_file : LeanNginxSpec.R9_root_serves_named_file :=
  LeanNginx.Requirements.R9_root_serves_named_file

theorem R10_alias_replaces_prefix : LeanNginxSpec.R10_alias_replaces_prefix :=
  LeanNginx.Requirements.R10_alias_replaces_prefix

theorem R12_try_files_uri : LeanNginxSpec.R12_try_files_uri :=
  LeanNginx.Requirements.R12_try_files_uri

theorem R20_ranges_in_file : LeanNginxSpec.R20_ranges_in_file :=
  LeanNginx.Requirements.R20_ranges_in_file

theorem R44_file_bytes : LeanNginxSpec.R44_file_bytes :=
  LeanNginx.Requirements.R44_file_bytes

theorem R50_ranges_multipart : LeanNginxSpec.R50_ranges_multipart :=
  LeanNginx.Requirements.R50_ranges_multipart

theorem R58_absolute_index : LeanNginxSpec.R58_absolute_index :=
  LeanNginx.Requirements.R58_absolute_index

theorem R22_gzip_choice : LeanNginxSpec.R22_gzip_choice := by
  unfold LeanNginxSpec.R22_gzip_choice
  exact ⟨fun eff req mime size h => LeanNginx.Spec.gzipApplies_requires eff req mime size h,
    fun hs i hi hg hr => LeanNginx.Spec.acceptsGzip_refused hs i hi hg hr⟩

end LeanNginxProofs
