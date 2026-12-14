import LeanNginx.Bytes
import LeanNginx.Config
/-!
# Vocabulary of `LeanNginx.Proofs.Config`

Definitions the requirements and specs are stated in, moved unchanged from
`SRC/LEAN/PROOFS/LeanNginx/Proofs/Config.lean` (which imports this module and proves
their properties). Definitions only: SPECS imports CODE and nothing from PROOFS.
-/

namespace LeanNginx.Proofs
set_option linter.unusedSimpArgs false
open LeanNginx

/-- Parse and elaborate a configuration text (no `include`). -/
def elabText (t : Bytes) : Except String (Config × List String) := parseDirectives t >>= elabConfig

/-- The elaborated configuration, if accepted. -/
def cfgOf (t : Bytes) : Option Config := match elabText t with | .ok (c, _) => some c | .error _ => none

/-- `Forall2 R xs ys`: the lists have the same length and `R` relates the elements at each
position. -/
inductive Forall2 {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | nil : Forall2 R [] []
  | cons {a b as bs} : R a b → Forall2 R as bs → Forall2 R (a :: as) (b :: bs)

/-- A directive is *accepted* in a block when it is not refused for security and is either
implemented and allowed there, or a listed no-effect knob without a block (never in `events`). -/
def Accepted (ctx : Ctx) (d : Directive) : Prop :=
  securityRejected.lookup d.name = none ∧ argsError d = none ∧
  ((∃ k, Known.ofName d.name = some k ∧ ctx ∈ k.ctxs) ∨
   (Known.ofName d.name = none ∧ ctx ≠ .events ∧
    (d.name ∈ silentDirectives ∨ d.name ∈ ignoredDirectives) ∧ d.block = none))

/-- The `auth_basic` value a block's text sets: from its (only) `auth_basic` directive. -/
def authOf (body : List Directive) : Option (Option Bytes) :=
  (body.find? (·.name == b!"auth_basic")).bind fun d => d.args.head?.map authArg

/-- Locations of a server, by their `location` directives. -/
def locDirs (body : List Directive) : List Directive := body.filter (·.name == b!"location")

/-- Servers of the http block, by their `server` directives. -/
def serverDirs (body : List Directive) : List Directive := body.filter (·.name == b!"server")

/-- `http` directives of the main level. -/
def httpDirs (ds : List Directive) : List Directive := ds.filter (·.name == b!"http")

/-- Escape a word for a double-quoted string: `"` and `\` get a backslash. -/
def escQ (w : Bytes) : Bytes := w.flatMap fun c => if c == 34 || c == 92 then [92, c] else [c]

end LeanNginx.Proofs
