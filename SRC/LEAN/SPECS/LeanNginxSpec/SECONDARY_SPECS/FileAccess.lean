import LeanNginxSpec.Vocabulary
/-!
# Secondary specs: FileAccess

The requirements these primary specs are made of, each stated in full as a `def … : Prop`
with its requirement text (sentence, details, source). The statements are those of
`SRC/LEAN/PROOFS/LeanNginx/Requirements.lean`; the proof of each spec, under the same name in
`SRC/LEAN/PROOFS/LeanNginxProofs/SECONDARY_SPECS/FileAccess.lean`, is that theorem, so Lean checks
on every build that the two statements are the same.
-/

set_option linter.unusedVariables false

namespace LeanNginxSpec
open LeanNginx LeanNginx.Proofs
open LeanNginx.Spec (securityNames)
open LeanNginx.Spec (rfcFileAnswer rfcStep3 rfcStep4 rfcStep5)
open LeanNginx.Spec (nginxSelect)
open LeanNginx.Model (Sat World Snap mops clientLink mAccept mLink run Chan Ev Rx)
open LeanNginx.Spec (ConnTrace PlainOnTls Clean txData ProxyTrace ProxyOnTrace reqBytes)
open LeanNginx.Spec (Exchange continueEv rxData tlsPlan closeNotify)
open LeanNginx.Spec (argOf LocHeadText hackmeConf serverView ImfFixdate)
open LeanNginx.Spec (Unsupported)
open LeanNginx.Spec (FieldLineRfc TokenRfc FieldValueRfc TCharRfc FieldVCharRfc)
open LeanNginx.Spec (LimLog FreeLog pauseLog limTransRun)
open LeanNginx.Spec (WRec wireOf appData IsKU linkProg)

/--SECONDARY SPEC
**R3. A request path is decoded exactly once, then normalised into safe segments.** The path
is percent-decoded once and never again (RFC 3986 §2.4; decoding twice turned `/%2561dmin` into
`/admin` behind the back of the location that was checked). The result has no empty, `.`, `..`,
slash or NUL segment. Its `$uri` reads back as the same path, and starts with exactly one `/`
(so `$uri` in a `Location` header can never become `//other-host`). Normalisation is faithful:
a path of safe segments, percent-encoded as the server writes it, normalises back to exactly
those segments (so `normalizePath` cannot, say, map everything to `/`).
Source: RFC 3986 §2.4, §5.2.4; nginx `$uri`.
-/
def R3_path_normalisation : Prop :=
    (∀ (raw : Bytes) (np : NPath), normalizePath raw = some np →
      (∃ d, percentDecode raw = some d ∧ normalizeDecoded d = some np) ∧
      (∀ s ∈ np.segs, Safe s) ∧
      normalizeDecoded np.uri = some np ∧
      (np.uri.head? = some 47 ∧ np.uri.tail.head? ≠ some 47)) ∧
    (∀ segs : List Bytes, (∀ s ∈ segs, Safe s) → segs ≠ [] →
      normalizePath (percentEncode (joinSegs segs)) = some { segs := segs, dir := false })

/--SECONDARY SPEC
**R7. No path traversal.** For every configuration, request and file-system state, every path
the server serves or lists is the chosen location's directory (`alias`, else `root`) followed by
safe segments. This includes nginx's own `alias` off-by-slash traversal
(`location /img { alias /data/img/; }` with `GET /img../secret`). For an alias without a trailing
`/`, nginx lets the rest of the URI continue the alias's last name (`location /img { alias
/data/img; }` serves `/img.bak/secret` from `/data/img.bak/secret`, beside the alias's folder);
leannginx answers such a request 404 (`Spec.route_alias_leaves`), so the directory is the alias
itself in every case (`baseOf`).
Source: CWE-22; nginx `root`, `alias`.
-/
def R7_no_traversal : Prop :=
  ∀ (h : HttpConf) (sv : Server) (req : Request) (v : Vars) (raw : Bytes) (np : NPath)
     (hn : normalizePath raw = some np) (o : Bytes → Option Kind),
    let l := (selectLocation sv.locations np.uri).getD defaultLocation
    ((route h sv req v np).run o).Touches (Under (baseOf l (effective h sv l)))

/--SECONDARY SPEC
**R8. Files outside the served directory cannot change the answer.** Two file systems that
agree on everything under the location's directory give the same answer, whatever else exists,
changes or is missing on the machine (no existence oracle for files outside the tree).
Source: CWE-200, CWE-22.
-/
def R8_outside_irrelevant : Prop :=
  ∀ (h : HttpConf) (sv : Server) (req : Request) (v : Vars) (raw : Bytes) (np : NPath)
     (hn : normalizePath raw = some np) (o₁ o₂ : Bytes → Option Kind),
    let l := (selectLocation sv.locations np.uri).getD defaultLocation
    (∀ path, Under (baseOf l (effective h sv l)) path → o₁ path = o₂ path) →
    (route h sv req v np).run o₁ = (route h sv req v np).run o₂

/--SECONDARY SPEC
**R13. Internal redirects stay inside the same guarantees.** When routing ends in an internal
redirect (an index file, a `try_files` fallback), the new path is made of safe segments again,
and routing it (with any method, query and variables) is again confined to the directory of the
location chosen for it. A written redirect target (`try_files` fallback, `error_page`) is not
decoded, and its query is made of request-target bytes.
Source: nginx `index`, `try_files`, `error_page`; RFC 3986 §2.4.
-/
def R13_internal_redirects : Prop :=
  ∀ (h : HttpConf) (sv : Server) (req req' : Request) (v v' : Vars) (raw : Bytes) (np : NPath)
     (hn : normalizePath raw = some np) (o : Bytes → Option Kind) (np' : NPath) (q : Option Bytes)
     (hr : (route h sv req v np).run o = .internal np' q),
    (∀ s ∈ np'.segs, Safe s) ∧
    (let l := (selectLocation sv.locations np'.uri).getD defaultLocation
     (route h sv req' v' np').Confined (Under (baseOf l (effective h sv l)))) ∧
    (∀ u np₂ q₂, internalTarget u = some (np₂, some q₂) → ∀ c ∈ q₂, targetByteOk c = true)

end LeanNginxSpec
