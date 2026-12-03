import SPEC.LeanNginxSpec.SPECS_FOR_HUMANS.Correctness.VirtualHosts
import PROOF.LeanNginx.SpecConfig
import PROOF.LeanNginx.SpecCore
import PROOF.LeanNginx.SpecServe
import PROOF.LeanNginx.SpecAuthRegex

/-!
# Proofs: Correctness, Virtual hosts

One theorem per spec of `SPECS_FOR_HUMANS/Correctness/VirtualHosts.lean`, with the spec's name and typed by
it. Each proof cites theorems of the specification suites (`PROOF/LeanNginx/Spec*.lean`).
-/

namespace LeanNginxProofs
open LeanNginx LeanNginx.Proofs

/-- Proof of the spec `LeanNginxSpec.R24_server_choice`. -/
theorem R24_server_choice : LeanNginxSpec.R24_server_choice := by
  unfold LeanNginxSpec.R24_server_choice
  intro servers port
  exact
    ⟨fun host s h => Spec.selectServer_port servers port host s h,
      fun h s hs hn => Spec.selectServer_exact servers port h s hs hn,
      fun h s hb => Spec.selectServer_wildcard servers port h s hb,
      fun h s hb => Spec.bestWildcard_longest h _ s hb,
      fun dom host h => Spec.nameMatches_wildcard dom host h,
      fun host hno => Spec.selectServer_fallback servers port host hno⟩

end LeanNginxProofs
