#!/bin/sh
# Packs the Linux release of leannginx (LeanNginx-linux-x86_64.tar.gz, made by build-release.sh)
# as a .deb, without rebuilding anything:
#   SRC/packaging/linux/make-deb.sh RELEASE_TAR_GZ DEB_VERSION OUT_DIR     (e.g. 1.0.0)
# Needs dpkg-dev (dpkg-deb, dpkg-shlibdeps). Writes OUT_DIR/LeanNginx-linux-x86_64.deb.
#   /opt/LeanNginx                          the archive, unchanged
#   /usr/bin/leannginx, /usr/bin/lnginx     links to /opt/LeanNginx/bin/lnginx
#   /etc/leannginx/{nginx.conf,mime.types}  configuration (conffiles), from deb/ and conf/
#   /usr/lib/systemd/system/leannginx.service   not enabled or started by the package
# The same archive and version give the same .deb (every time stamp is the archive's newest).
set -eu
[ $# -eq 3 ] || { echo "usage: $0 RELEASE_TAR_GZ DEB_VERSION OUT_DIR" >&2; exit 2; }
in=$1 ver=$2 out=$3
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
chmod 755 "$T"; umask 022
P=$T/p
mkdir -p "$P/DEBIAN" "$P/opt" "$P/usr/bin" "$P/etc/leannginx" "$P/usr/lib/systemd/system" "$P/usr/share/doc/leannginx"
tar -xzf "$in" -C "$P/opt" --no-same-owner
[ "$(ls "$P/opt")" = LeanNginx ] || { echo "$in: expected one folder LeanNginx" >&2; exit 1; }
R=$P/opt/LeanNginx
[ -d "$R/deb" ] || { echo "$in has no deb/ folder (made before the .deb existed)" >&2; exit 1; }
export SOURCE_DATE_EPOCH; SOURCE_DATE_EPOCH=$(find "$R" -printf '%T@\n' | sort -n | tail -1 | cut -d. -f1)

ln -s /opt/LeanNginx/bin/lnginx "$P/usr/bin/leannginx"
ln -s /opt/LeanNginx/bin/lnginx "$P/usr/bin/lnginx"
install -m 644 "$R/deb/nginx.conf" "$P/etc/leannginx/nginx.conf"
install -m 644 "$R/conf/mime.types" "$P/etc/leannginx/mime.types"
install -m 644 "$R/deb/leannginx.service" "$P/usr/lib/systemd/system/leannginx.service"
install -m 644 "$R/deb/README.Debian" "$P/usr/share/doc/leannginx/README.Debian"
printf 'LeanNginx, built by VeriLib from https://github.com/Beneficial-AI-Foundation/leannginx\nLicence: MIT. The text is in /opt/LeanNginx/LICENSE.\n' \
  > "$P/usr/share/doc/leannginx/copyright"
printf '/etc/leannginx/nginx.conf\n/etc/leannginx/mime.types\n' > "$P/DEBIAN/conffiles"

cat > "$P/DEBIAN/postinst" <<'X'
#!/bin/sh
set -e
if [ "$1" = configure ] && [ -d /run/systemd/system ]; then
  systemctl daemon-reload >/dev/null 2>&1 || true
  # an upgrade restarts a running server; a new install starts nothing
  if systemctl is-active --quiet leannginx.service; then systemctl restart leannginx.service || true; fi
fi
if [ "$1" = configure ] && [ -z "${2:-}" ]; then
  echo "leannginx: not started. Start it now and at boot: sudo systemctl enable --now leannginx"
  echo "leannginx: it serves http://127.0.0.1:8080/ with /etc/leannginx/nginx.conf"
fi
X
cat > "$P/DEBIAN/prerm" <<'X'
#!/bin/sh
set -e
if [ "$1" = remove ] && [ -d /run/systemd/system ]; then
  systemctl disable --now leannginx.service >/dev/null 2>&1 || true
fi
X
cat > "$P/DEBIAN/postrm" <<'X'
#!/bin/sh
set -e
if [ -d /run/systemd/system ]; then systemctl daemon-reload >/dev/null 2>&1 || true; fi
if [ "$1" = purge ]; then
  rm -rf /var/log/leannginx /var/log/private/leannginx /var/lib/leannginx /var/lib/private/leannginx
  rmdir /etc/leannginx 2>/dev/null || true
fi
X
chmod 755 "$P/DEBIAN/postinst" "$P/DEBIAN/prerm" "$P/DEBIAN/postrm"

mkdir -p "$T/debian"; printf 'Source: x\n\nPackage: x\nArchitecture: amd64\n' > "$T/debian/control"
dep=$(cd "$T" && dpkg-shlibdeps -O "$R/bin/lnginx" | sed 's/^shlibs:Depends=//')
size=$(du -sk --apparent-size "$P/opt" "$P/usr" "$P/etc" | awk '{s+=$1} END {print s}')
cat > "$P/DEBIAN/control" <<X
Package: leannginx
Version: $ver
Architecture: amd64
Maintainer: Beneficial AI Foundation <support@beneficialaifoundation.org>
Installed-Size: $size
Depends: $dep
Section: httpd
Priority: optional
Homepage: https://veriapps.org/apps/leannginx
Description: web server that reads nginx configuration, written in Lean
 The leannginx command serves static sites and works as a reverse proxy, with
 HTTPS from LeanTLS and gzip from lean-zip. It reads nginx's configuration
 syntax and supports a small part of its directives. It is written in Lean 4,
 with proofs about how it parses, routes and answers requests. It runs beside
 the distribution's nginx package: own command, configuration, service and port.
X
(cd "$P" && find opt usr etc -type f | LC_ALL=C sort | xargs -d '\n' md5sum > DEBIAN/md5sums)
find "$P" -print0 | xargs -0 touch -h -d "@$SOURCE_DATE_EPOCH"
mkdir -p "$out"
f=$out/LeanNginx-linux-x86_64.deb
dpkg-deb --root-owner-group -Zxz --build "$P" "$f" > /dev/null

# The package's /opt/LeanNginx must be the archive itself.
mkdir "$T/a" "$T/b"; tar -xzf "$in" -C "$T/a" --no-same-owner; dpkg-deb -x "$f" "$T/b"
diff -r --no-dereference "$T/a/LeanNginx" "$T/b/opt/LeanNginx"
echo "wrote $f (Depends: $dep)"; sha256sum "$f"
