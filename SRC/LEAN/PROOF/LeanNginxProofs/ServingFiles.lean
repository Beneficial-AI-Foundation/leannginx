import SPEC.LeanNginxSpec.SPECS_FOR_HUMANS.Correctness.ServingFiles
import PROOF.LeanNginx.SpecConfig
import PROOF.LeanNginx.SpecCore
import PROOF.LeanNginx.SpecServe
import PROOF.LeanNginx.SpecAuthRegex

/-!
# Proofs: Correctness, Serving files

One theorem per spec of `SPECS_FOR_HUMANS/Correctness/ServingFiles.lean`, with the spec's name and typed by
it. Each proof cites theorems of the specification suites (`PROOF/LeanNginx/Spec*.lean`).
-/

namespace LeanNginxProofs
open LeanNginx LeanNginx.Proofs

/-- Proof of the spec `LeanNginxSpec.R9_root_serves_named_file`. -/
theorem R9_root_serves_named_file : LeanNginxSpec.R9_root_serves_named_file := by
  unfold LeanNginxSpec.R9_root_serves_named_file
  intro h sv req v raw np hn o l hl hsv hret hpx htf hal hm hd
  exact
    Spec.route_serves_root_file h sv req v raw np hn o l hl hsv hret hpx htf hal hm hd

/-- Proof of the spec `LeanNginxSpec.R10_alias_replaces_prefix`. -/
theorem R10_alias_replaces_prefix : LeanNginxSpec.R10_alias_replaces_prefix := by
  unfold LeanNginxSpec.R10_alias_replaces_prefix
  intro h sv req v raw np hn o l hl hsv hret hpx htf a hal hm hd p rest hsegs hne hpre
  exact
    Spec.route_serves_alias_file h sv req v raw np hn o l hl hsv hret hpx htf a hal hm hd p rest
      hsegs hne hpre

/-- Proof of the spec `LeanNginxSpec.R12_try_files_uri`. -/
theorem R12_try_files_uri : LeanNginxSpec.R12_try_files_uri := by
  unfold LeanNginxSpec.R12_try_files_uri
  intro h sv req v raw np hn hv o l hl hal items last htf hitems path size mtime hr
  exact
    Spec.tryFiles_uri_serves_request_file h sv req v raw np hn hv o l hl hal items last htf hitems
      path size mtime hr

end LeanNginxProofs
