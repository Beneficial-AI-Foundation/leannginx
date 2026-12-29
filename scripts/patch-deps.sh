#!/usr/bin/env bash
# Apply the local Lean 4.36 port of lean-zip to the checked-out dependency.
#
# leannginx is on Lean 4.36 (LeanTLS a103db5 needs it); lean-zip's commit f5ee0f4 (pinned in
# lakefile.lean) declares Lean 4.37 and three of the proofs used here fail on 4.36: one uses the lemma
# `BitVec.ctz_zero`, which 4.36 does not have, and in two a `dsimp only` has nothing to do. (Modules of
# lean-zip that leannginx does not import are not patched; Zip.Spec.InflateFastCorrect fails on 4.36 too.)
# SRC/LEAN/patches/lean-zip-f5ee0f4-lean-v4.36.patch puts back what lean-zip had there before its move to
# 4.37 (proof scripts only; no definition and no theorem statement changes).
#
# Run after `lake update --keep-toolchain` or a fresh clone has fetched .lake/packages/lean-zip, and
# before `lake build`. Idempotent. Remove this step once leannginx is on Lean 4.37.
set -euo pipefail
cd "$(dirname "$0")/.."
PATCH="$PWD/SRC/LEAN/patches/lean-zip-f5ee0f4-lean-v4.36.patch"
PKG=.lake/packages/lean-zip
if [ ! -d "$PKG" ]; then
  echo "no $PKG yet: run 'lake update --keep-toolchain' (or 'lake build', which fetches it) first" >&2
  exit 1
fi
cd "$PKG"
if git apply --reverse --check "$PATCH" 2>/dev/null; then
  echo "lean-zip: 4.36 patch already applied"
else
  git apply "$PATCH"
  echo "lean-zip: 4.36 patch applied"
fi
