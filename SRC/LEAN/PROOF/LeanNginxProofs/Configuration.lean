import SPEC.LeanNginxSpec.SPECS_FOR_HUMANS.Correctness.Configuration
import PROOF.LeanNginx.SpecConfig
import PROOF.LeanNginx.SpecCore
import PROOF.LeanNginx.SpecServe
import PROOF.LeanNginx.SpecAuthRegex

/-!
# Proofs: Correctness, Configuration

One theorem per spec of `SPECS_FOR_HUMANS/Correctness/Configuration.lean`, with the spec's name and typed by
it. Each proof cites theorems of the specification suites (`PROOF/LeanNginx/Spec*.lean`).
-/

namespace LeanNginxProofs
open LeanNginx LeanNginx.Proofs

/-- Proof of the spec `LeanNginxSpec.R27_config_faithful`. -/
theorem R27_config_faithful : LeanNginxSpec.R27_config_faithful := by
  unfold LeanNginxSpec.R27_config_faithful
  refine ⟨Spec.elabConfig_auth_faithful, ?_, ?_, Spec.takeQuoted_escaped, Spec.vector_lex_escapes⟩
  · intro d sv h
    obtain ⟨body, hb, _, hF, hN⟩ := Spec.elabServer_locations d sv h
    obtain ⟨body', _, hb', sv0, hf, _, _⟩ := elabServer_ok d sv h
    have hbb : body' = body := Option.some.inj (hb'.symm.trans hb)
    subst hbb
    exact ⟨body', hb, hF, hN, (Spec.fold_auth_at_most_once _ _ serverStep_settings body' _ sv0 hf).2⟩
  · intro d l h
    obtain ⟨body, hb, kind, uri, _, hf⟩ := elabLocation_ok d l h
    exact ⟨body, hb, (Spec.fold_auth_at_most_once _ _ (locStep_settings _) body _ l hf).2⟩

end LeanNginxProofs
