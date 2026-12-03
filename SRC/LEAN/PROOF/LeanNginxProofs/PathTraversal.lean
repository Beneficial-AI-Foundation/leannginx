import SPEC.LeanNginxSpec.SPECS_FOR_HUMANS.Security.PathTraversal
import PROOF.LeanNginx.SpecConfig
import PROOF.LeanNginx.SpecCore
import PROOF.LeanNginx.SpecServe
import PROOF.LeanNginx.SpecAuthRegex

/-!
# Proofs: Security, Path traversal

One theorem per spec of `SPECS_FOR_HUMANS/Security/PathTraversal.lean`, with the spec's name and typed by
it. Each proof cites theorems of the specification suites (`PROOF/LeanNginx/Spec*.lean`).
-/

namespace LeanNginxProofs
open LeanNginx LeanNginx.Proofs

/-- Proof of the spec `LeanNginxSpec.R7_no_traversal`. -/
theorem R7_no_traversal : LeanNginxSpec.R7_no_traversal := by
  unfold LeanNginxSpec.R7_no_traversal
  intro h sv req v raw np hn o
  exact
    Spec.route_serves_under h sv req v raw np hn o

/-- Proof of the spec `LeanNginxSpec.R3_path_normalisation`. -/
theorem R3_path_normalisation : LeanNginxSpec.R3_path_normalisation := by
  unfold LeanNginxSpec.R3_path_normalisation
  exact
    ⟨fun raw np h => ⟨Spec.normalizePath_decodes_once raw np h, Spec.normalizePath_segments_safe raw np h,
      Spec.normalizePath_uri_stable raw np h, Spec.normalizePath_uri_rooted raw np h⟩,
     fun segs hs hne => Spec.normalizePath_encode_join segs hs hne⟩

/-- Proof of the spec `LeanNginxSpec.R13_internal_redirects`. -/
theorem R13_internal_redirects : LeanNginxSpec.R13_internal_redirects := by
  unfold LeanNginxSpec.R13_internal_redirects
  intro h sv req req' v v' raw np hn o np' q hr
  exact
    ⟨Spec.route_internal_safe h sv req v np (normalizePath_safe raw np hn) o np' q hr,
      Spec.route_confined_after_redirect h sv req req' v v' raw np hn o np' q hr,
      fun u np₂ q₂ ht => Spec.internalTarget_query_ok u np₂ q₂ ht⟩

end LeanNginxProofs
