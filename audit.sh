#!/bin/sh
# Regenerate SRC/LEAN/PROOFS/LeanNginx/Audit.lean (the axiom audit of every requirement and suite
# theorem). Run after changing specs.
set -e
cd "$(dirname "$0")"
lake build LeanNginx.Requirements $(sed -n 's/^SPEC_MODULES = \[\(.*\)\]/\1/p' scripts/gen_audit.py | tr -d '",' | sed 's/[^ ]*/LeanNginx.&/g')
python3 -I scripts/gen_audit.py
lake build
