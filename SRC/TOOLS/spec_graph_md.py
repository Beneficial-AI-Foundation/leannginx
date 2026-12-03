#!/usr/bin/env python3
"""Turn SPEC/dependencies.json (from SpecGraph.lean) into a readable DEPENDENCIES.md.
    python3 ../TOOLS/spec_graph_md.py SPEC/dependencies.json > SPEC/DEPENDENCIES.md   (from SRC/LEAN)"""
import json, sys
g = json.load(open(sys.argv[1], encoding="utf-8"))
used_by = {s: sorted(a for a, deps in g.items() if s in deps) for s in g}
short = lambda n: n.split(".")[-1]
print("# Spec dependencies\n")
print("Generated from the elaborated proofs by `SRC/TOOLS/SpecGraph.lean` (see `dependencies.json`).")
print("A spec is PRIMARY when no other spec's proof uses it, SECONDARY when one does.\n")
prim = [s for s in g if not used_by[s]]
print(f"{len(g)} specs: {len(prim)} PRIMARY, {len(g) - len(prim)} SECONDARY.\n")
print("| Spec | Class | Uses | Used by |")
print("|---|---|---|---|")
def key(n):
    s = short(n); num = s.split("_")[0][1:]
    return (int(num) if num.isdigit() else 10**6, s)
for s in sorted(g, key=key):
    print(f"| `{short(s)}` | {'PRIMARY' if not used_by[s] else 'SECONDARY'} | "
          f"{', '.join('`' + short(d) + '`' for d in g[s]) or '–'} | "
          f"{', '.join('`' + short(d) + '`' for d in used_by[s]) or '–'} |")
