import LeanNginxSpec.SPECS_FOR_HUMANS.Correctness.ReverseProxy
import LeanNginxProofs.SECONDARY_SPECS.ReverseProxy
/-!
# Proofs: Correctness, Passing requests on

Each primary spec is proved from the proofs of the secondary specs it is made of.
-/

namespace LeanNginxProofs

theorem the_proxy_passes_headers_on_unchanged_and_does_not_loop : LeanNginxSpec.the_proxy_passes_headers_on_unchanged_and_does_not_loop := by
  unfold LeanNginxSpec.the_proxy_passes_headers_on_unchanged_and_does_not_loop
  exact ⟨R35_proxy_manners,
    R40d_proxy_fields,
    R62_proxy_conditionals_and_classes⟩

end LeanNginxProofs
