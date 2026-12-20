#!/usr/bin/env bash
# Apply the local Lean 4.36 port of lean-zip to the checked-out dependency.
#
# leannginx is on Lean 4.36 (LeanTLS a103db5 needs it); lean-zip's newest commit, 2f7a63f (pinned in
# lakefile.lean), declares Lean 4.35-rc2 and three of its proofs fail on 4.36: simp now folds
# `(1 : UInt32) <<< 31` and `(1 : UInt64) <<< 15/30/45` into literals before using hypotheses that
# mention the shift. SRC/LEAN/patches/lean-zip-2f7a63f-lean-v4.36.patch restates those hypotheses with the
# literals (proof scripts only; no definition and no theorem statement changes).
#
# Run after `lake update --keep-toolchain` or a fresh clone has fetched .lake/packages/lean-zip, and
# before `lake build`. Idempotent. Remove this step once lean-zip has a commit that builds on 4.36.
set -euo pipefail
cd "$(dirname "$0")/.."
PATCH="$PWD/SRC/LEAN/patches/lean-zip-2f7a63f-lean-v4.36.patch"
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
