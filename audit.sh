#!/bin/sh
# The project's checks, in order:
# 1. specs.csv and the VeriApps Challenge are what SRC/TOOLS generates from the primary specs, and the layers
#    import one way (CODE <- SPECS <- PROOFS; CODE has only the listed foreign functions);
# 2. regenerate SRC/LEAN/PROOFS/LeanNginx/Audit.lean (the axiom audit of every requirement and suite
#    theorem) and build everything, which fails on any axiom other than propext, Classical.choice,
#    Quot.sound (lean-zip's bv_decide axioms allowed only for gzip_roundtrip, BV_DECIDE_OK);
# 3. the axiom audit of every spec in specs.csv (only the three standard axioms).
# Run after changing specs.
set -e
cd "$(dirname "$0")"
python3 SRC/TOOLS/specs_csv.py --check
python3 SRC/TOOLS/make_challenge.py --check
python3 SRC/TOOLS/check_layers.py
lake build LeanNginx.Requirements $(sed -n 's/^SPEC_MODULES = \[\(.*\)\]/\1/p' scripts/gen_audit.py | tr -d '",' | sed 's/[^ ]*/LeanNginx.&/g')
python3 -I scripts/gen_audit.py
lake build
python3 SRC/packaging/check_axioms.py specs.csv LeanNginxProofs LeanNginxProofs | tail -1
