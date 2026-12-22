#!/bin/sh
# CI check of the .deb (Ubuntu with systemd and sudo), from the lnginx that `lake build lnginx` made:
# stages an archive the way build-release.sh step 3 does, packs it with make-deb.sh, installs it,
# checks the commands, the configuration and the unit, runs the service and asks it for /health,
# then removes and purges the package.
set -eu
root=$(cd "$(dirname "$0")/../../.." && pwd -P); cd "$root"
check() { if eval "$2"; then echo "ok   $1"; else echo "FAIL $1"; exit 1; fi; }
work=$(mktemp -d); trap 'rm -rf "$work"' EXIT
dist=$work/dist/LeanNginx
mkdir -p "$dist/bin"
cp .lake/build/bin/lnginx "$dist/bin/"; strip "$dist/bin/lnginx"
cp -R conf html "$dist/"; cp -R SRC/packaging/linux/deb "$dist/deb"
rm -f "$dist/html/files/random.bin" "$dist/conf/localhost.crt" "$dist/conf/localhost.key"
cp LICENSE "$dist/"
(cd "$work/dist" && tar --sort=name --owner=0 --group=0 --numeric-owner -czf "$work/rel.tar.gz" LeanNginx)
command -v dpkg-shlibdeps > /dev/null || { sudo apt-get update -qq && sudo apt-get install -y -qq dpkg-dev; }
sh SRC/packaging/linux/make-deb.sh "$work/rel.tar.gz" 0.1.0~ci "$work/out"
sh SRC/packaging/linux/make-deb.sh "$work/rel.tar.gz" 0.1.0~ci "$work/out2" > /dev/null
check "same .deb twice" 'cmp "$work/out/LeanNginx-linux-x86_64.deb" "$work/out2/LeanNginx-linux-x86_64.deb"'
deb=$work/out/LeanNginx-linux-x86_64.deb
sudo apt-get install -y -qq "$deb"
check "leannginx -v" 'leannginx -v | grep -q leannginx/'
check "config test" 'leannginx -t -c /etc/leannginx/nginx.conf'
check "unit installed" 'test -f /usr/lib/systemd/system/leannginx.service'
check "unit not enabled" '[ "$(systemctl is-enabled leannginx 2>/dev/null || true)" = disabled ]'
check "not started" '! systemctl is-active --quiet leannginx'
sudo systemctl enable --now leannginx || { sudo journalctl -u leannginx --no-pager | tail -30; exit 1; }
for i in 1 2 3 4 5 6 7 8 9 10; do curl -fsS http://127.0.0.1:8080/health > "$work/h" 2>/dev/null && break; sleep 1; done
check "service answers /health" '[ "$(cat "$work/h" 2>/dev/null)" = ok ]'
check "service serves /opt/LeanNginx/html" 'curl -fsS http://127.0.0.1:8080/ | cmp -s - /opt/LeanNginx/html/index.html'
check "access log written" 'sudo test -s /var/log/leannginx/access.log'
# HTTPS as the comments in nginx.conf say, with a key that only root can read
openssl req -x509 -newkey ec -pkeyopt ec_paramgen_curve:prime256v1 -nodes -days 2 -subj /CN=localhost \
  -addext subjectAltName=DNS:localhost -keyout "$work/k" -out "$work/c" 2>/dev/null
sudo install -m 644 "$work/c" /etc/leannginx/localhost.crt
sudo install -m 600 "$work/k" /etc/leannginx/localhost.key
sudo sed -i '/^    # server {/,/^    # }/ s/^    # /    /' /etc/leannginx/nginx.conf
sudo systemctl restart leannginx
for i in 1 2 3 4 5 6 7 8 9 10; do curl -fsS --cacert "$work/c" https://localhost:8443/ > "$work/s" 2>/dev/null && break; sleep 1; done
check "HTTPS with a key readable only by root" 'cmp -s "$work/s" /opt/LeanNginx/html/index.html'
sudo rm /etc/leannginx/localhost.crt /etc/leannginx/localhost.key
sudo apt-get remove -y -qq leannginx
check "removed and stopped" '! systemctl is-active --quiet leannginx && ! test -e /usr/bin/leannginx'
sudo apt-get purge -y -qq leannginx
check "purged" '! test -e /etc/leannginx && ! sudo test -e /var/log/leannginx'
