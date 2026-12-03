#!/usr/bin/env python3
"""Fail unless the proof of every spec in specs.csv (column D) exists and uses only the standard axioms.
    python3 SRC/packaging/check_axioms.py specs.csv <ProofNamespace> <Module> [<Module> ...]
e.g. check_axioms.py specs.csv LeanNginxProofs PROOF.LeanNginxProofs
Run from the Lake project folder (it uses `lake env lean`). A name that already contains a dot
is used as written; a short name is looked up as <ProofNamespace>.<name>, the proof theorem.

One listed exception (BV_DECIDE_OK): R22's gzip round trip is lean-zip's theorem, and lean-zip
proves some bit-vector lemmas with `bv_decide`. Those proofs add axioms named
`…._native.bv_decide.ax_…`, which trust Lean's compiled LRAT checker (as `native_decide` trusts the
compiler). Only the names listed may use them, and only them; anything else (a `sorry`, a
`native_decide`, another axiom) fails as usual."""
import csv, re, subprocess, sys, tempfile

ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}
BV_DECIDE_OK = {'LeanNginxProofs.R22_gzip'}
ns, modules = sys.argv[2], sys.argv[3:]
rows = list(csv.reader(open(sys.argv[1], encoding='utf-8')))[1:]
names = [r[3].strip() for r in rows if len(r) > 3 and r[3].strip()]
if not names:
    sys.exit('no Lean names in specs.csv')
full = [n if '.' in n else f'{ns}.{n}' for n in names]
src = ''.join(f'import {m}\n' for m in modules) + ''.join(f'#print axioms {n}\n' for n in full)
with tempfile.NamedTemporaryFile('w', suffix='.lean', delete=False) as f:
    f.write(src)
r = subprocess.run(['lake', 'env', 'lean', f.name], capture_output=True, text=True)
out = r.stdout + r.stderr
if r.returncode != 0:
    sys.exit('lean failed (unknown name?):\n' + out)
# Each line reads "'<name>' depends on axioms: [a, b]" or "'<name>' does not depend on any axioms".
found = re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", out)
if len(found) != len(full):
    sys.exit(f'expected {len(full)} results, got {len(found)}:\n' + out)
bad, trusted = [], []
for name, axioms in found:
    used = {a.strip() for a in axioms.split(',') if a.strip()}
    if name in BV_DECIDE_OK:
        bv = {a for a in used if '._native.bv_decide.ax_' in a}
        if bv:
            trusted.append(f'{name}: {len(bv)} bv_decide axioms of lean-zip')
        used -= bv
    if used - ALLOWED:
        bad.append(f'{name}: {sorted(used - ALLOWED)}')
if bad:
    sys.exit('non-standard axioms (sorryAx means a sorry):\n' + '\n'.join(bad))
for t in trusted:
    print('trusted (listed):', t)
print(f'axioms ok: {len(full)} specs')
