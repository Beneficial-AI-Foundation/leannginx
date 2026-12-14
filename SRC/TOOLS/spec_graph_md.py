#!/usr/bin/env python3
"""Turn dependencies.json (from SpecGraph.lean) into a readable DEPENDENCIES.md.
    python3 SRC/TOOLS/spec_graph_md.py SRC/LEAN/SPECS/dependencies.json specs.csv > SRC/LEAN/SPECS/DEPENDENCIES.md
A spec is PRIMARY when specs.csv lists it (its docstring says /--PRIMARY SPEC), else SECONDARY."""
import csv, json, sys
g = json.load(open(sys.argv[1], encoding="utf-8"))
primary = {r[3] for r in csv.reader(open(sys.argv[2], encoding="utf-8")) if len(r) > 3 and r[3]} - {"Lean name"}
short = lambda n: n.split(".")[-1]
used_by = {s: sorted(a for a, deps in g.items() if s in deps) for s in g}
missing = primary - {short(s) for s in g}
if missing:
    sys.exit(f"specs.csv names without a proof in the graph: {', '.join(sorted(missing))}")
cls = lambda s: "PRIMARY" if short(s) in primary else "SECONDARY"
def key(n):
    s = short(n); num = s.split("_")[0][1:]
    return (cls(n) != "PRIMARY", int("".join(c for c in num if c.isdigit()) or 10**6) if s.startswith("R") else 0, s)
print("# Spec dependencies\n")
print("Generated from the elaborated proofs by `SRC/TOOLS/SpecGraph.lean` (see `dependencies.json`).")
print("A spec is PRIMARY when `specs.csv` lists it, SECONDARY otherwise. \"Uses\" lists the specs whose")
print("proofs its proof uses.\n")
n_prim = sum(1 for s in g if cls(s) == "PRIMARY")
print(f"{len(g)} specs: {n_prim} PRIMARY, {len(g) - n_prim} SECONDARY.\n")
unused = [short(s) for s in g if cls(s) == "SECONDARY" and not used_by[s]]
if unused:
    print("SECONDARY specs no PRIMARY spec uses: " + ", ".join(f"`{u}`" for u in sorted(unused)) + ".\n")
print("| Spec | Class | Uses | Used by |")
print("|---|---|---|---|")
for s in sorted(g, key=key):
    print(f"| `{short(s)}` | {cls(s)} | "
          f"{', '.join('`' + short(d) + '`' for d in g[s]) or '–'} | "
          f"{', '.join('`' + short(d) + '`' for d in used_by[s]) or '–'} |")
