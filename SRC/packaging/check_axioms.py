#!/usr/bin/env python3
"""Fail unless the proof of every spec in specs.csv (column D) exists and uses only the standard axioms.
    python3 SRC/packaging/check_axioms.py specs.csv <ProofNamespace> <Module> [<Module> ...]
e.g. check_axioms.py specs.csv LeanNginxProofs LeanNginxProofs
Run from the repository root after `lake build` (it uses `lake env lean`). A name that already
contains a dot is used as written; a short name is looked up as <ProofNamespace>.<name>, the proof.

Allowed: propext, Classical.choice, Quot.sound. Anything else fails: a `sorry` (sorryAx), a
`native_decide` (…._native…), or the `bv_decide` axioms of lean-zip, which R22's gzip round trip
uses. That round trip is therefore a SECONDARY spec only (`R22_gzip`); the primary spec about gzip
uses `R22_gzip_choice`, which does not need it. `audit.sh` (LeanNginx/Audit.lean) audits all R1–R76
and lists that exception explicitly."""
import csv, re, subprocess, sys, tempfile

ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}
if len(sys.argv) < 4:
    sys.exit(__doc__)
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
if [n for n, _ in found] != full:
    sys.exit(f'expected {len(full)} results in order, got {len(found)}:\n' + out)
bad = []
for name, axioms in found:
    used = {a.strip() for a in axioms.split(',') if a.strip()}
    print(f'{name}: {", ".join(sorted(used)) or "no axioms"}')
    if used - ALLOWED:
        bad.append(f'{name}: {sorted(used - ALLOWED)}')
if bad:
    sys.exit('non-standard axioms (sorryAx means a sorry):\n' + '\n'.join(bad))
print(f'axioms ok: {len(full)} specs, only {", ".join(sorted(ALLOWED))}')
