import CODE.LeanNginx

/-!
# The vocabulary of the requirements

Definitions used only to *state* R1–R33 (`SPECS_FOR_HUMANS`). They describe; they compute nothing
the server runs. Each keeps the namespace it had when it lived next to its lemmas in `PROOF`, so
the proofs read unchanged: `LeanNginx` for the predicates on routing programs and answers,
`LeanNginx.Proofs` for the configuration, proxy, framing and regex vocabulary, `LeanNginx.Spec` for
`securityNames`.
-/

set_option linter.unusedVariables false

namespace LeanNginx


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
  dropTrailingSlash (match l.alias with | some a => a | none => eff.root.getD defaultRoot)

/-- What a finished action touches on disk. -/
def Action.Touches (P : Bytes → Prop) : Action → Prop
  | .file p _ _ => P p
  | .autoindex p => P p
  | _ => True

/-- What a final answer touches on disk: the file or directory of its source action. -/
def Final.Touches (P : Bytes → Prop) (f : Final) : Prop :=
  match f.source with
  | some a => a.Touches P
  | none => True

/-- Every path a serve program asks about, serves or lists satisfies `P`, whatever the answers. -/
def SStep.Confined (P : Bytes → Prop) : SStep → Prop
  | .done f => f.Touches P
  | .stat p k => P p ∧ ∀ r, (k r).Confined P

end LeanNginx

namespace LeanNginx.Proofs
open LeanNginx

/-- `p` is the file the path `np` names in location `l`. -/
def FileOf (l : Location) (eff : Settings) (np : NPath) (p : Bytes) : Prop :=
  ∃ base segs, fsTarget l eff np = some (base, segs) ∧ p = base ++ joinSegs segs

/-- `Forall2 R xs ys`: the lists have the same length and `R` relates the elements at each
position. -/
inductive Forall2 {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | nil : Forall2 R [] []
  | cons {a b as bs} : R a b → Forall2 R as bs → Forall2 R (a :: as) (b :: bs)

/-- A directive is *accepted* in a block when it is not refused for security and is either
implemented and allowed there, or a listed no-effect knob without a block (never in `events`). -/
def Accepted (ctx : Ctx) (d : Directive) : Prop :=
  securityRejected.lookup d.name = none ∧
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

/-- A well-formed chunk: a non-empty run of at most 16 hex digits whose value is the length of
the (non-empty) data. -/
def GoodChunk (ch : Bytes × Bytes) : Prop :=
  ch.1 ≠ [] ∧ ch.1.length ≤ maxChunkDigits ∧ (∀ c ∈ ch.1, (hexVal? c).isSome = true) ∧
    hexNum ch.1 = ch.2.length ∧ ch.2 ≠ []

/-- No head ends at or after the first non-empty-line byte and before `k`. -/
def NoEndBefore (b : ByteArray) (k : Nat) : Prop :=
  ∀ j, skipNL b 0 ≤ j → j < k → headEndAt b j = none

/-- The POSIX classes, each with its ASCII definition (PCRE2 without UCP). -/
def posixSpec (name : Bytes) (x : UInt8) : Bool :=
  if name == b!"alpha" then isAlpha x
  else if name == b!"digit" then isDigit x
  else if name == b!"alnum" then isAlpha x || isDigit x
  else if name == b!"upper" then isUpper x
  else if name == b!"lower" then isLowerA x
  else if name == b!"space" then x == 32 || (9 ≤ x && x ≤ 13)
  else if name == b!"blank" then x == 32 || x == 9
  else if name == b!"punct" then 33 ≤ x && x ≤ 126 && !(isAlpha x || isDigit x)
  else if name == b!"xdigit" then isDigit x || (65 ≤ x && x ≤ 70) || (97 ≤ x && x ≤ 102)
  else if name == b!"word" then isAlpha x || isDigit x || x == 95
  else if name == b!"cntrl" then x < 32 || x == 127
  else if name == b!"graph" then 33 ≤ x && x ≤ 126
  else if name == b!"print" then 32 ≤ x && x ≤ 126
  else if name == b!"ascii" then x < 128
  else false

def posixNames : List Bytes :=
  [b!"alpha", b!"digit", b!"alnum", b!"upper", b!"lower", b!"space", b!"blank", b!"punct",
   b!"xdigit", b!"word", b!"cntrl", b!"graph", b!"print", b!"ascii"]

end LeanNginx.Proofs

namespace LeanNginx.Spec
open LeanNginx

/-- Access-control and header-rewriting directives of stock nginx that leannginx does not
implement. Accepting any of them silently would leave a hole the operator believes is closed. -/
def securityNames : List Bytes :=
  [b!"allow", b!"deny", b!"satisfy", b!"limit_except", b!"internal", b!"if", b!"rewrite",
   b!"set", b!"ssl_verify_client", b!"ssl_client_certificate", b!"ssl_verify_depth", b!"ssl_crl",
   b!"proxy_set_header", b!"proxy_hide_header", b!"proxy_pass_header", b!"proxy_ssl_verify",
   b!"auth_request", b!"auth_jwt", b!"limit_req", b!"limit_conn", b!"limit_rate",
   b!"valid_referers", b!"secure_link", b!"set_real_ip_from", b!"real_ip_header", b!"add_trailer",
   b!"more_set_headers", b!"more_clear_headers", b!"user", b!"include", b!"map", b!"geo", b!"upstream", b!"disable_symlinks"]

end LeanNginx.Spec
