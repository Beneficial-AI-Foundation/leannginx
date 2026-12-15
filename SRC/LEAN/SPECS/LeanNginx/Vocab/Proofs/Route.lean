import LeanNginx.Bytes
import LeanNginx.Config
import LeanNginx.Route
import LeanNginx.Uri
/-!
# Vocabulary of `LeanNginx.Proofs.Route`

Definitions the requirements and specs are stated in, moved unchanged from
`SRC/LEAN/PROOFS/LeanNginx/Proofs/Route.lean` (which imports this module and proves
their properties). Definitions only: SPECS imports CODE and nothing from PROOFS.
-/

namespace LeanNginx
set_option linter.unusedSimpArgs false

/-- Every path a stat program asks about, serves, or lists satisfies `P`, whatever the
answers to its `stat` questions are. -/
def Step.Confined (P : Bytes → Prop) : Step → Prop
  | .done (.file p _ _) => P p
  | .done (.autoindex p) => P p
  | .done _ => True
  | .stat p k => P p ∧ ∀ r, (k r).Confined P

/-- `p` is `base/seg₁/…/segₙ` with every segment safe. -/
def Under (base p : Bytes) : Prop := ∃ segs, (∀ s ∈ segs, Safe s) ∧ p = base ++ joinSegs segs

/-- The directory a location serves from: its `alias`, else the effective `root`. -/
def baseOf (l : Location) (eff : Settings) : Bytes :=
  match l.alias with
  | some a => dropTrailingSlash a
  | none => dropTrailingSlash (eff.root.getD defaultRoot)

/-- What a finished action touches on disk. -/
def Action.Touches (P : Bytes → Prop) : Action → Prop
  | .file p _ _ => P p
  | .autoindex p => P p
  | _ => True

end LeanNginx
