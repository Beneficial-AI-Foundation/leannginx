#!/bin/bash
# leannginx (lnginx) release for macOS on Apple silicon, offline and reproducible.
#   bash SRC/packaging/macos/release.sh <deps_dir> <out_dir>
# Not yet run on VeriLib's macOS builder.
set -euo pipefail
[ $# -eq 2 ] || { echo "usage: $0 <deps_dir> <out_dir>" >&2; exit 2; }
ROOT=$(cd "$(dirname "$0")/../../.." && pwd -P)
DEPS=$(cd "$1" && pwd -P); mkdir -p "$2"; OUT=$(cd "$2" && pwd -P)
TOOLCHAIN=${LEAN_TOOLCHAIN:-$HOME/.elan/toolchains/leanprover--lean4---v4.36.0}
OUTPUT=LeanNginx-macos-arm64.zip
fail() { echo "release.sh: $*" >&2; exit 1; }

[ "$(uname -s)/$(uname -m)" = Darwin/arm64 ] || fail "macOS on Apple silicon required"
"$TOOLCHAIN/bin/lean" --version | grep -q 'version 4.36.0,' || fail "$TOOLCHAIN is not Lean 4.36.0"
: "${SOURCE_DATE_EPOCH:=$(git -C "$ROOT" log -1 --format=%ct)}"; export SOURCE_DATE_EPOCH

# A fixed environment: nothing from the user, the locale or Homebrew leaks in.
export TZ=UTC LC_ALL=C LANG=C PYTHONDONTWRITEBYTECODE=1
export PATH="$TOOLCHAIN/bin:/usr/bin:/bin:/usr/sbin:/sbin"
export MACOSX_DEPLOYMENT_TARGET=14.0 ZERO_AR_DATE=1
unset CFLAGS CPPFLAGS LDFLAGS CC CXX

WORK=$(mktemp -d); WORK=$(cd "$WORK" && pwd -P); trap 'rm -rf "$WORK"' EXIT
sh "$ROOT/SRC/packaging/stage-deps.sh" "$DEPS" "$WORK"

cd "$ROOT"
lake build > "$WORK/build.log" 2>&1 || { cat "$WORK/build.log"; exit 1; }
cat "$WORK/build.log"
lake build lnginx
if grep -q "declaration uses 'sorry'" "$WORK/build.log"; then echo "sorry in the build" >&2; exit 1; fi
python3 SRC/TOOLS/specs_csv.py --check
python3 SRC/TOOLS/make_challenge.py --check
python3 SRC/TOOLS/check_layers.py
python3 SRC/packaging/check_axioms.py specs.csv LeanNginxProofs LeanNginxProofs
.lake/build/bin/lnginx -t -p "$ROOT"

# Stage, sign ad hoc (VeriLib adds its own signature to the release), pack.
STAGE="$WORK/dist/LeanNginx"; mkdir -p "$STAGE/bin"
cp .lake/build/bin/lnginx "$STAGE/bin/"
cp -R conf html "$STAGE/"
rm -f "$STAGE/html/files/random.bin" "$STAGE/conf/localhost.crt" "$STAGE/conf/localhost.key"
cp LICENSE "$STAGE/"
strip -S "$STAGE/bin/lnginx"
codesign --force --sign - "$STAGE/bin/lnginx"
otool -l "$STAGE/bin/lnginx" | grep -A3 LC_BUILD_VERSION | grep -q 'minos 14.0' || fail "does not target macOS 14.0"
python3 SRC/packaging/pack_zip.py "$STAGE" "$OUT/$OUTPUT"
shasum -a 256 "$OUT/$OUTPUT"
