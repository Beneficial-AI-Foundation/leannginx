#!/bin/sh
# Builds, checks and packs the Linux release of leannginx (the lnginx server), offline and
# reproducibly.
#   SRC/packaging/linux/build-release.sh LEAN_PREFIX DEPS_DIR OUT_ARCHIVE
# DEPS_DIR holds the Lake dependencies of SRC/packaging/sources.txt as <source>/<file> or <file>.
set -eu
[ $# -eq 3 ] || { echo "usage: $0 LEAN_PREFIX DEPS_DIR OUT_ARCHIVE" >&2; exit 2; }
lean=$1 deps=$2 out=$3
: "${SOURCE_DATE_EPOCH:?SOURCE_DATE_EPOCH must be set}"
export PATH="$lean/bin:$PATH" TZ=UTC LC_ALL=C.UTF-8
root=$(cd "$(dirname "$0")/../../.." && pwd -P)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
"$lean/bin/lean" --version | grep -q 'version 4.36.0,' || { echo "$lean is not Lean 4.36.0" >&2; exit 1; }

# 0. Lake dependencies from DEPS_DIR (sha256-checked), lean-zip patched for Lean 4.36.
sh "$root/SRC/packaging/stage-deps.sh" "$deps" "$work"

# 1. Build the three libraries (every proof, including Drepper's SHA-256-crypt vector: about
#    3 GB of memory) and the executable. Lean reports every sorry as "declaration uses 'sorry'".
cd "$root"
lake build > "$work/build.log" 2>&1 || { cat "$work/build.log"; exit 1; }
cat "$work/build.log"
lake build lnginx
if grep -q "declaration uses 'sorry'" "$work/build.log"; then echo "sorry in the build" >&2; exit 1; fi

# 2. Checks: specs.csv is current, the axiom audit of every spec in it, and the server's own
#    configuration test on the default site (scripts/smoke.sh needs curl and openssl and is run
#    by developers, not here).
python3 SRC/TOOLS/specs_csv.py --check
python3 SRC/TOOLS/make_challenge.py --check
python3 SRC/TOOLS/check_layers.py
python3 SRC/packaging/check_axioms.py specs.csv LeanNginxProofs LeanNginxProofs
.lake/build/bin/lnginx -t -p "$root"

# 3. Stage: the binary, the default site (conf/, html/) it serves from its prefix, the licence, and
#    deb/ (make-deb.sh packs this archive as a .deb without rebuilding).
dist="$work/dist/LeanNginx"
mkdir -p "$dist/bin"
cp .lake/build/bin/lnginx "$dist/bin/"
strip "$dist/bin/lnginx"
cp -R conf html "$dist/"
cp -R SRC/packaging/linux/deb "$dist/deb"   # what make-deb.sh adds for the .deb (config, systemd unit)
rm -f "$dist/html/files/random.bin" "$dist/conf/localhost.crt" "$dist/conf/localhost.key"
cp LICENSE "$dist/"

# 4. Pack deterministically.
(cd "$work/dist" && tar --sort=name --mtime="@$SOURCE_DATE_EPOCH" --owner=0 --group=0 --numeric-owner \
  --mode=a+rX,u+w,go-w --pax-option=exthdr.name=%d/PaxHeaders/%f,delete=atime,delete=ctime \
  -cf - LeanNginx) | gzip -n -9 > "$out"
echo "wrote $out"; sha256sum "$out"
