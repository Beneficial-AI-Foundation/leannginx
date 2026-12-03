import SPEC.LeanNginxSpec.Vocabulary

/-!
# Privacy: Disclosure

Disclosure: what the server reveals about files it does not serve.
-/

set_option linter.unusedVariables false

namespace LeanNginxSpec
open LeanNginx LeanNginx.Proofs

/--PRIMARY SPEC
For a request whose path the server accepts, two disks that have the same contents inside the
directory of the location handling it get exactly the same answer: files outside that directory,
whether they exist, change or are missing, cannot change the answer.

**R8. Files outside the served directory cannot change the answer.** Two file systems that
agree on everything under the location's directory give the same answer, whatever else exists,
changes or is missing on the machine (no existence oracle for files outside the tree).
Source: CWE-200, CWE-22. -/
def R8_outside_irrelevant : Prop :=
  ∀ (h : HttpConf) (sv : Server) (req : Request) (v : Vars) (raw : Bytes) (np : NPath)
    (hn : normalizePath raw = some np) (o₁ o₂ : Bytes → Option Kind),
    let l := (selectLocation sv.locations np.uri).getD defaultLocation
    (∀ path, Under (baseOf l (effective h sv l)) path → o₁ path = o₂ path) →
    (route h sv req v np).run o₁ = (route h sv req v np).run o₂

/--PRIMARY SPEC
If the server answers with a directory listing, 'autoindex on' is in effect for the location that
handled the request.

**R11. No directory listing unless it is switched on.** If the answer is a directory
listing, `autoindex on` is in effect for the location that handled the request.
Source: nginx documentation, `autoindex`; CWE-548. -/
def R11_listing_only_if_enabled : Prop :=
  ∀ (h : HttpConf) (sv : Server) (req : Request) (v : Vars) (np : NPath) (o : Bytes → Option Kind)
    (p : Bytes) (hr : (route h sv req v np).run o = .autoindex p),
    let l := (selectLocation sv.locations np.uri).getD defaultLocation
    (effective h sv l).autoindex = some true

end LeanNginxSpec
