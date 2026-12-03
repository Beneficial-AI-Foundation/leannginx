#!/bin/sh
# Builds, checks and packs the Linux release of leannginx (the lnginx server), offline and
# reproducibly.
#   SRC/packaging/linux/build-release.sh LEAN_PREFIX DEPS_DIR OUT_ARCHIVE
# DEPS_DIR holds the Lake dependencies as <name>/<file> (VeriLib's /deps layout) or <file>.
set -eu
[ $# -eq 3 ] || { echo "usage: $0 LEAN_PREFIX DEPS_DIR OUT_ARCHIVE" >&2; exit 2; }
lean=$1 deps=$2 out=$3
: "${SOURCE_DATE_EPOCH:?SOURCE_DATE_EPOCH must be set}"
export PATH="$lean/bin:$PATH" TZ=UTC LC_ALL=C.UTF-8
root=$(cd "$(dirname "$0")/../../.." && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

# 0. Lake dependencies from DEPS_DIR, not the network. A path entry in
#    .lake/package-overrides.json replaces the manifest's git entry; if Lake ignored it, it
#    would try to clone and fail loudly (no network). One "lake-name source-name file" per
#    dependency, at the revs in SRC/LEAN/lake-manifest.json; keep in sync with veriapps-build.toml.
mkdir -p "$root/SRC/LEAN/.lake"
entries=""
for spec in \
  "leantls leantls leantls-4e8c4a3697157679c5924c07eca34a237cd62490.tar.gz" \
  "«lean-zip» lean-zip lean-zip-2f7a63f38195bc667a926881b55d10c9f8a88eeb.tar.gz" \
  "zipCommon zipCommon lean-zip-common-a9ffa91f53ff542c3ce96619d7b455d676e8ebc9.tar.gz"; do
  set -- $spec; name=$1 src=$2 file=$3
  path="$deps/$src/$file"; [ -f "$path" ] || path="$deps/$file"
  mkdir -p "$work/deps/$src"
  tar -xzf "$path" -C "$work/deps/$src" --strip-components=1
  cfg=lakefile.lean; [ -f "$work/deps/$src/lakefile.toml" ] && cfg=lakefile.toml
  entries="$entries${entries:+,}{\"type\":\"path\",\"name\":\"$name\",\"dir\":\"$work/deps/$src\",\"inherited\":false,\"scope\":\"\",\"configFile\":\"$cfg\",\"manifestFile\":\"lake-manifest.json\"}"
done
printf '{"version": "1.3.0", "packages": [%s]}\n' "$entries" > "$root/SRC/LEAN/.lake/package-overrides.json"

# 1. Build the libraries (every proof, including Drepper's SHA-256-crypt vector: about 3 GB and
#    several minutes) and the executable. Lean reports every sorry as "declaration uses 'sorry'";
#    fail on it (comments that mention sorry are fine).
cd "$root/SRC/LEAN"
lake build > "$work/build.log" 2>&1 || { cat "$work/build.log"; exit 1; }
cat "$work/build.log"
lake build lnginx
if grep -q "declaration uses 'sorry'" "$work/build.log"; then echo "sorry in the build" >&2; exit 1; fi

# 2. Checks: the axiom audit of specs.csv; the server's own configuration test on the default
#    site (the proofs are the test suite; SRC/scripts/smoke.sh needs curl and openssl and is run
#    by developers, not here).
python3 "$root/SRC/packaging/check_axioms.py" "$root/specs.csv" LeanNginxProofs PROOF.LeanNginxProofs
.lake/build/bin/lnginx -t -p "$root/SRC"

# 3. Stage: the binary, the default site (conf/, html/) it serves from its prefix, the licence.
dist="$work/dist/LeanNginx"
mkdir -p "$dist/bin"
cp .lake/build/bin/lnginx "$dist/bin/"
strip "$dist/bin/lnginx"
cp -R "$root/SRC/conf" "$root/SRC/html" "$dist/"
rm -f "$dist/html/files/random.bin" "$dist/conf/localhost.crt" "$dist/conf/localhost.key"
[ -f "$root/LICENSE" ] && cp "$root/LICENSE" "$dist/"

# 4. Pack deterministically.
(cd "$work/dist" && tar --sort=name --mtime="@$SOURCE_DATE_EPOCH" --owner=0 --group=0 --numeric-owner \
  --mode=a+rX,u+w,go-w --pax-option=exthdr.name=%d/PaxHeaders/%f,delete=atime,delete=ctime \
  -cf - LeanNginx) | gzip -n -9 > "$out"
echo "wrote $out"; sha256sum "$out"
