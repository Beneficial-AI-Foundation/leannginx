import SPEC.LeanNginxSpec.SPECS_FOR_HUMANS.Security.ErrorAnswersAndLogs
import PROOF.LeanNginx.SpecConfig
import PROOF.LeanNginx.SpecCore
import PROOF.LeanNginx.SpecServe
import PROOF.LeanNginx.SpecAuthRegex

/-!
# Proofs: Security, Error answers and logs

One theorem per spec of `SPECS_FOR_HUMANS/Security/ErrorAnswersAndLogs.lean`, with the spec's name and typed by
it. Each proof cites theorems of the specification suites (`PROOF/LeanNginx/Spec*.lean`).
-/

namespace LeanNginxProofs
open LeanNginx LeanNginx.Proofs

/-- Proof of the spec `LeanNginxSpec.R32_errors_and_logs`. -/
theorem R32_errors_and_logs : LeanNginxSpec.R32_errors_and_logs := by
  unfold LeanNginxSpec.R32_errors_and_logs
  intro h port req vars users o
  have hallow := Spec.serveRequest_405_allow h port req vars users o
  refine ⟨fun ct body ex hr => ?_, fun dir uri ex hr => ?_,
    fun p size mtime eff code ex hr =>
      Spec.serveRequest_errorPage_headers h port req vars users o p size mtime eff code ex hr,
    Spec.logEscape_safe, Spec.accessLine_one_line, Spec.cycleLogLine_safe⟩
  · rw [hr] at hallow; exact hallow rfl
  · rw [hr] at hallow; exact hallow rfl

end LeanNginxProofs
