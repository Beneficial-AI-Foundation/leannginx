import Lean
open Lean

/-!
The spec dependency graph, from the elaborated proofs (not from text search).

Run from the repository root after `lake build`:

    lake env lean --run SRC/TOOLS/SpecGraph.lean > SRC/LEAN/SPECS/dependencies.json
    python3 SRC/TOOLS/spec_graph_md.py SRC/LEAN/SPECS/dependencies.json specs.csv > SRC/LEAN/SPECS/DEPENDENCIES.md

A spec is a constant `LeanNginxSpec.x`; its proof is the theorem whose type is that constant.
There is an edge `A → B` when the proof of A uses the proof of B, directly or through helpers that
are not themselves spec proofs. Whether a spec is PRIMARY or SECONDARY is its docstring marker
(the PRIMARY ones are those of specs.csv), not its place in the graph.
-/

/-- Root module of the proofs, the spec namespace, and the namespaces that belong to this project. -/
def proofRoot : Name := `LeanNginxProofs
def specNs : Name := `LeanNginxSpec
def ourRoots : List Name := [`LeanNginxSpec, `LeanNginxProofs, `LeanNginx]

def ours (n : Name) : Bool := ourRoots.any (·.isPrefixOf n)

/-- The constants a declaration's type and value mention. (`ConstantInfo.getUsedConstants` is
not available on this toolchain; `Expr.getUsedConstants` is.) -/
def usedConsts (ci : ConstantInfo) : List Name :=
  (ci.type.getUsedConstants ++ ((ci.value? (allowOpaque := true)).map (·.getUsedConstants) |>.getD #[])).toList

/-- spec name ↦ proof name: theorems whose type is a spec constant `LeanNginxSpec.x`. -/
def specProofs (env : Environment) : Std.HashMap Name Name := Id.run do
  let mut m := {}
  for (n, ci) in env.constants.toList do
    if let .thmInfo t := ci then
      if let .const s _ := t.type then
        if specNs.isPrefixOf s && ours n then m := m.insert s n
  return m

/-- The specs whose proofs a proof uses, looking through helpers that are not spec proofs. -/
partial def usedSpecs (env : Environment) (proofOf : Std.HashMap Name Name) (start : Name) : Array Name := Id.run do
  let specOf : Std.HashMap Name Name := proofOf.fold (fun acc s p => acc.insert p s) {}
  let mut seen : Std.HashSet Name := {}
  let mut todo := (env.find? start).map usedConsts |>.getD []
  let mut out := #[]
  while !todo.isEmpty do
    let c := todo.head!
    todo := todo.tail!
    if seen.contains c || !ours c then continue
    seen := seen.insert c
    if let some s := specOf.get? c then
      out := out.push s                      -- another spec's proof: an edge, stop here
    else if let some ci := env.find? c then
      todo := usedConsts ci ++ todo   -- a helper: look inside
  return out

def quote (n : Name) : String := "\"" ++ toString n ++ "\""

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := proofRoot }] {} 0
  let proofOf := specProofs env
  let specs := proofOf.toList.map (·.1) |>.toArray.qsort (toString · < toString ·)
  let mut lines := #[]
  for s in specs do
    let deps := (usedSpecs env proofOf (proofOf.get! s)).qsort (toString · < toString ·)
    lines := lines.push s!"  {quote s}: [{", ".intercalate (deps.toList.map quote)}]"
  IO.println ("{\n" ++ ",\n".intercalate lines.toList ++ "\n}")
