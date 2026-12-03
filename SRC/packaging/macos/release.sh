#!/bin/bash
# leannginx (lnginx) release for macOS on Apple silicon, offline and reproducible.
#   bash SRC/packaging/macos/release.sh <deps_dir> <out_dir>
# Not yet run on VeriLib's macOS builder (see the pull request).
set -euo pipefail
[ $# -eq 2 ] || { echo "usage: $0 <deps_dir> <out_dir>" >&2; exit 2; }
ROOT=$(cd "$(dirname "$0")/../../.." && pwd -P)
DEPS=$(cd "$1" && pwd -P); mkdir -p "$2"; OUT=$(cd "$2" && pwd -P)
TOOLCHAIN=${LEAN_TOOLCHAIN:-$HOME/.elan/toolchains/leanprover--lean4---v4.35.0}
OUTPUT=LeanNginx-macos-arm64.zip
fail() { echo "release.sh: $*" >&2; exit 1; }

[ "$(uname -s)/$(uname -m)" = Darwin/arm64 ] || fail "macOS on Apple silicon required"
"$TOOLCHAIN/bin/lean" --version | grep -q 'version 4.35.0,' || fail "$TOOLCHAIN is not Lean 4.35.0"
: "${SOURCE_DATE_EPOCH:=$(git -C "$ROOT" log -1 --format=%ct)}"; export SOURCE_DATE_EPOCH

# A fixed environment: nothing from the user, the locale or Homebrew leaks in.
export TZ=UTC LC_ALL=C LANG=C PYTHONDONTWRITEBYTECODE=1
export PATH="$TOOLCHAIN/bin:/usr/bin:/bin:/usr/sbin:/sbin"
export MACOSX_DEPLOYMENT_TARGET=14.0 ZERO_AR_DATE=1
unset CFLAGS CPPFLAGS LDFLAGS CC CXX

# Pinned sources: Lake name, source name, file, sha256. Keep in sync with veriapps-build.toml.
SOURCES="
leantls    leantls    leantls-4e8c4a3697157679c5924c07eca34a237cd62490.tar.gz          284ccdbe765a0d9d7970c793e97b116b0140acb5dc3e9ec57a8bca78880edef0
«lean-zip» lean-zip   lean-zip-2f7a63f38195bc667a926881b55d10c9f8a88eeb.tar.gz         8f21efcf0bb7cc5ebbefccd8947b59b324a236ff331fc2d2a56715a86d162e64
zipCommon  zipCommon  lean-zip-common-a9ffa91f53ff542c3ce96619d7b455d676e8ebc9.tar.gz  656b54bb0ff186e98ec1e33c550744ed56508b7c5213b5177bc1fcbc42ae90c6
"
WORK=$(mktemp -d); WORK=$(cd "$WORK" && pwd -P); trap 'rm -rf "$WORK"' EXIT
entries=""
while read -r name src file sha; do
  [ -n "$name" ] || continue
  path="$DEPS/$src/$file"; [ -f "$path" ] || path="$DEPS/$file"
  [ "$(shasum -a 256 "$path" | cut -d' ' -f1)" = "$sha" ] || fail "sha256 mismatch: $file"
  mkdir -p "$WORK/deps/$src"; tar -xzf "$path" -C "$WORK/deps/$src" --strip-components=1
  cfg=lakefile.lean; [ -f "$WORK/deps/$src/lakefile.toml" ] && cfg=lakefile.toml
  entries="$entries${entries:+,}{\"type\":\"path\",\"name\":\"$name\",\"dir\":\"$WORK/deps/$src\",\"inherited\":false,\"scope\":\"\",\"configFile\":\"$cfg\",\"manifestFile\":\"lake-manifest.json\"}"
done <<< "$SOURCES"
mkdir -p "$ROOT/SRC/LEAN/.lake"
printf '{"version": "1.3.0", "packages": [%s]}\n' "$entries" > "$ROOT/SRC/LEAN/.lake/package-overrides.json"

cd "$ROOT/SRC/LEAN"
lake build > "$WORK/build.log" 2>&1 || { cat "$WORK/build.log"; exit 1; }
cat "$WORK/build.log"
lake build lnginx
if grep -q "declaration uses 'sorry'" "$WORK/build.log"; then echo "sorry in the build" >&2; exit 1; fi
python3 "$ROOT/SRC/packaging/check_axioms.py" "$ROOT/specs.csv" LeanNginxProofs PROOF.LeanNginxProofs
.lake/build/bin/lnginx -t -p "$ROOT/SRC"

# Stage, sign ad hoc (VeriLib adds its own signature to the release), pack.
STAGE="$WORK/dist/LeanNginx"; mkdir -p "$STAGE/bin"
cp .lake/build/bin/lnginx "$STAGE/bin/"
cp -R "$ROOT/SRC/conf" "$ROOT/SRC/html" "$STAGE/"
rm -f "$STAGE/html/files/random.bin" "$STAGE/conf/localhost.crt" "$STAGE/conf/localhost.key"
[ -f "$ROOT/LICENSE" ] && cp "$ROOT/LICENSE" "$STAGE/"
strip -S "$STAGE/bin/lnginx"
codesign --force --sign - "$STAGE/bin/lnginx"
otool -l "$STAGE/bin/lnginx" | grep -A3 LC_BUILD_VERSION | grep -q 'minos 14.0' || fail "does not target macOS 14.0"
python3 "$ROOT/SRC/packaging/pack_zip.py" "$STAGE" "$OUT/$OUTPUT"
shasum -a 256 "$OUT/$OUTPUT"
