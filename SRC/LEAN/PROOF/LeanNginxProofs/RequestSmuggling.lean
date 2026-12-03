import SPEC.LeanNginxSpec.SPECS_FOR_HUMANS.Security.RequestSmuggling
import PROOF.LeanNginx.SpecConfig
import PROOF.LeanNginx.SpecCore
import PROOF.LeanNginx.SpecServe
import PROOF.LeanNginx.SpecAuthRegex

/-!
# Proofs: Security, Request smuggling

One theorem per spec of `SPECS_FOR_HUMANS/Security/RequestSmuggling.lean`, with the spec's name and typed by
it. Each proof cites theorems of the specification suites (`PROOF/LeanNginx/Spec*.lean`).
-/

namespace LeanNginxProofs
open LeanNginx LeanNginx.Proofs

/-- Proof of the spec `LeanNginxSpec.R1_request_head`. -/
theorem R1_request_head : LeanNginxSpec.R1_request_head := by
  unfold LeanNginxSpec.R1_request_head
  intro head r h
  exact
    ⟨Spec.parseRequest_method_token head r h, Spec.parseRequest_minor head r h,
      fun f hf => ⟨(Spec.parseRequest_fields head r h f hf).1, (Spec.parseRequest_fields head r h f hf).2,
        Spec.parseRequest_names_lower head r h f hf⟩,
      Spec.parseRequest_head_lines head r h,
      Spec.parseRequest_no_transfer_encoding head r h, Spec.parseRequest_content_length head r h,
      Spec.parseRequest_no_content_length head r h, Spec.parseRequest_singletons head r h,
      Spec.parseRequest_http11_host head r h⟩

/-- Proof of the spec `LeanNginxSpec.R30_framing`. -/
theorem R30_framing : LeanNginxSpec.R30_framing := by
  unfold LeanNginxSpec.R30_framing
  exact
    ⟨fun buf k mb req hs he bs be h => Spec.frame_ready buf k mb req hs he bs be h,
      fun buf k mb hk => Spec.frame_incremental buf k mb hk,
      fun buf k mb code h => Spec.frame_reject buf k mb code h,
      fun ka req code complete =>
        ⟨(Spec.keepAfter_spec ka req code complete).1, (Spec.keepAfter_spec ka req code complete).2.1⟩,
      (Spec.keepAfter_spec 0 default 0 false).2.2.1, (Spec.keepAfter_spec 0 default 0 false).2.2.2⟩

end LeanNginxProofs
