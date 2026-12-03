import SPEC.LeanNginxSpec.SPECS_FOR_HUMANS.Security.ReverseProxy
import PROOF.LeanNginx.SpecConfig
import PROOF.LeanNginx.SpecCore
import PROOF.LeanNginx.SpecServe
import PROOF.LeanNginx.SpecAuthRegex

/-!
# Proofs: Security, Reverse proxy

One theorem per spec of `SPECS_FOR_HUMANS/Security/ReverseProxy.lean`, with the spec's name and typed by
it. Each proof cites theorems of the specification suites (`PROOF/LeanNginx/Spec*.lean`).
-/

namespace LeanNginxProofs
open LeanNginx LeanNginx.Proofs

/-- Proof of the spec `LeanNginxSpec.R17_proxy_target`. -/
theorem R17_proxy_target : LeanNginxSpec.R17_proxy_target := by
  unfold LeanNginxSpec.R17_proxy_target
  intro h sv req v np o up target hr
  exact
    ⟨fun hu => Spec.route_proxy_target h sv req v np o up target hr hu,
      fun hq => Spec.route_proxy_target_clean h sv req v np o up target hr hq⟩

/-- Proof of the spec `LeanNginxSpec.R31_proxy_heads`. -/
theorem R31_proxy_heads : LeanNginxSpec.R31_proxy_heads := by
  unfold LeanNginxSpec.R31_proxy_heads
  exact
    ⟨Spec.upstreamFields_host, Spec.upstreamFields_cl, Spec.forwardable_spec,
      fun m t host hs n h => Spec.upstreamHead_lf m t host hs n h, Spec.relayable_spec,
      fun tokens date code hs fr adds keep =>
        ⟨Spec.clientFields_cl tokens date code hs fr adds keep,
          Spec.clientFields_te tokens date code hs fr adds keep⟩,
      fun code hs fr h => Spec.upstreamFraming_spec code hs fr h,
      fun head code hs fr h => Spec.upstreamVerdict_final head code hs fr h,
      fun cs rest h => Spec.dechunk_exact cs rest h, Spec.relay_counted⟩

end LeanNginxProofs
