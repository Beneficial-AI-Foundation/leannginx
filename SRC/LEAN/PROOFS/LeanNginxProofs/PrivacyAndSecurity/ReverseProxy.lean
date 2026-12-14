import LeanNginxSpec.SPECS_FOR_HUMANS.«Privacy & Security».ReverseProxy
import LeanNginxProofs.SECONDARY_SPECS.ReverseProxy
/-!
# Proofs: Privacy & Security, Requests passed on to another server

Each primary spec is proved from the proofs of the secondary specs it is made of.
-/

namespace LeanNginxProofs

theorem forwarded_paths_cannot_be_bent : LeanNginxSpec.forwarded_paths_cannot_be_bent := by
  unfold LeanNginxSpec.forwarded_paths_cannot_be_bent
  exact ⟨R17_proxy_target,
    R53_proxy_uri_confined,
    R74_proxy_target_len⟩

theorem forwarded_headers_are_unambiguous : LeanNginxSpec.forwarded_headers_are_unambiguous := by
  unfold LeanNginxSpec.forwarded_headers_are_unambiguous
  exact ⟨R31_proxy_heads,
    R36_proxy_set_header,
    R75_upstream_host⟩

end LeanNginxProofs
