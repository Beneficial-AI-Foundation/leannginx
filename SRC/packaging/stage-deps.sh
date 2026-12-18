#!/bin/sh
# Unpacks the pinned Lake dependencies from DEPS_DIR into WORK_DIR/deps, checks each archive's
# sha256, applies the Lean 4.36 patch to lean-zip, and points Lake at them with
# .lake/package-overrides.json, so `lake build` needs no network.
#   sh SRC/packaging/stage-deps.sh DEPS_DIR WORK_DIR
# DEPS_DIR holds the archives as <source>/<file> (VeriLib's /deps layout) or <file>; the list is
# SRC/packaging/sources.txt. The lean-zip patch (SRC/LEAN/patches/lean-zip-2f7a63f-lean-v4.36.patch, the
# same one scripts/patch-deps.sh applies in a developer checkout) is checked against its sha256
# here and applied with `patch -p1 -N -F0` (no fuzz) to the freshly unpacked lean-zip tree, which is the
# pinned commit's archive, so the result is the same on every run; the build stops if the patch
# does not apply cleanly.
set -eu
[ $# -eq 2 ] || { echo "usage: $0 DEPS_DIR WORK_DIR" >&2; exit 2; }
deps=$1 work=$2
root=$(cd "$(dirname "$0")/../.." && pwd -P)
PATCH="$root/SRC/LEAN/patches/lean-zip-2f7a63f-lean-v4.36.patch"
PATCH_SHA256=364e68c18916c77e19c43a38d8eb53217d84a3b1f3368bfd4ae8cf7f38ad4b3c
sha256() { if command -v sha256sum >/dev/null; then sha256sum "$1"; else shasum -a 256 "$1"; fi | cut -d' ' -f1; }
fail() { echo "stage-deps: $*" >&2; exit 1; }

[ "$(sha256 "$PATCH")" = "$PATCH_SHA256" ] || fail "sha256 mismatch: $PATCH"
entries=""
grep -v '^#' "$root/SRC/packaging/sources.txt" | while read -r name src file sha; do
  [ -n "$name" ] || continue
  path="$deps/$src/$file"; [ -f "$path" ] || path="$deps/$file"
  [ -f "$path" ] || fail "missing $file in $deps"
  [ "$(sha256 "$path")" = "$sha" ] || fail "sha256 mismatch: $file"
  rm -rf "$work/deps/$src"; mkdir -p "$work/deps/$src"
  tar -xzf "$path" -C "$work/deps/$src" --strip-components=1
  if [ "$src" = lean-zip ]; then
    patch -p1 -N -F0 -s -d "$work/deps/$src" -i "$PATCH" || fail "lean-zip patch does not apply"
  fi
  cfg=lakefile.lean; [ -f "$work/deps/$src/lakefile.toml" ] && cfg=lakefile.toml
  printf '%s\n' "{\"type\":\"path\",\"name\":\"$name\",\"dir\":\"$work/deps/$src\",\"inherited\":false,\"scope\":\"\",\"configFile\":\"$cfg\",\"manifestFile\":\"lake-manifest.json\"}"
done > "$work/entries" || exit 1
n=$(wc -l < "$work/entries")
[ "$n" -eq "$(grep -v '^#' "$root/SRC/packaging/sources.txt" | grep -c .)" ] || fail "staged $n packages"
mkdir -p "$root/.lake"
{ printf '{"version": "1.3.0", "packages": ['; paste -sd, "$work/entries"; printf ']}\n'; } > "$root/.lake/package-overrides.json"
echo "stage-deps: $n packages staged in $work/deps, lean-zip patched"
