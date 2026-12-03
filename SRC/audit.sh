#!/bin/sh
# Regenerate SRC/LEAN/PROOF/LeanNginx/Audit.lean (the axiom audit of every spec). Run after changing specs.
set -e
cd "$(dirname "$0")/LEAN"
lake build PROOF.LeanNginx.Requirements $(sed -n 's/^SPEC_MODULES = \[\(.*\)\]/\1/p' ../scripts/gen_audit.py | tr -d '",' | sed 's/[^ ]*/PROOF.LeanNginx.&/g')
python3 -I ../scripts/gen_audit.py
lake build
