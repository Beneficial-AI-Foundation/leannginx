#!/bin/sh
# End-to-end smoke check of a built lnginx binary against the sample site in ./html.
# Not where correctness comes from (that is LeanNginx/Spec.lean); it checks the IO shell.
# Usage: scripts/smoke.sh [path/to/lnginx]
set -u
cd "$(dirname "$0")/.."
BIN=${1:-.lake/build/bin/lnginx}
# SMOKE_PORT moves all four ports (to run beside another smoke run)
PORT=${SMOKE_PORT:-18089}
UP=$((PORT + 1))
TLSPORT=$((PORT + 2))
LOOPPORT=$((PORT + 4))
TMP=$(mktemp -d)
trap 'kill $SRV $UPS 2>/dev/null; rm -rf "$TMP"' EXIT
mkdir -p "$TMP/up" && echo "from upstream" > "$TMP/up/u.txt"
[ -f html/files/random.bin ] || head -c 300000 /dev/urandom > html/files/random.bin
openssl req -x509 -newkey ec -pkeyopt ec_paramgen_curve:prime256v1 -nodes -keyout "$TMP/ec.key" \
  -out "$TMP/ec.crt" -days 2 -subj /CN=localhost -addext "subjectAltName=DNS:localhost" 2>/dev/null
openssl req -x509 -newkey rsa:2048 -nodes -keyout "$TMP/rsa.key" -out "$TMP/rsa.crt" -days 2 \
  -subj /CN=rsa.test -addext "subjectAltName=DNS:rsa.test" 2>/dev/null
python3 -c "print('<p>compress me</p>' * 2000)" > "$TMP/page.html"
echo "smoke:$(openssl passwd -5 hunter2)" > "$TMP/users"
# Drepper's SHA-256-crypt vector as glibc writes it (rounds=1000), and the same hash claiming
# rounds=10: glibc would write rounds=1000 for that setting, so nginx never matches it.
echo 'r1000:$5$rounds=1000$roundstoolow$yfvwcWrQ8l/K0DAWyuPMDNHpIVlTQebY9l/gL972bIC' >> "$TMP/users"
echo 'r10:$5$rounds=10$roundstoolow$yfvwcWrQ8l/K0DAWyuPMDNHpIVlTQebY9l/gL972bIC' >> "$TMP/users"
mkdir -p "$TMP/site/q" "$TMP/site/secret" "$TMP/ls"
echo "games" > "$TMP/site/q/games.html"; echo "secret page" > "$TMP/site/secret/s.html"
echo "custom 401" > "$TMP/site/e401.html"; echo "custom 405" > "$TMP/site/e405.html"
touch "$TMP/ls/javascript:alert(1)"
# allow/deny (server acl.test): files in every location's directory
for d in open no closed mixed net net2 idx ep c403 c403b both; do mkdir -p "$TMP/acl/$d"; echo "$d page" > "$TMP/acl/$d/a.txt"; done
echo "closed index" > "$TMP/acl/idx/index.html"; echo "closed error page" > "$TMP/acl/closed/e.html"
echo "custom 403" > "$TMP/acl/open/e403.html"
echo "from the future" > "$TMP/site/q/future.txt"; touch -t 203501010000 "$TMP/site/q/future.txt"
python3 -I scripts/smoke_upstream.py $UP "$TMP/up" >/dev/null 2>&1 & UPS=$!
cat > "$TMP/t.conf" <<CONF
http {
  include $(pwd)/conf/mime.types;
  access_log $TMP/access.log;
  server {
    listen 127.0.0.1:$PORT;
    server_name localhost;
    root $(pwd)/html;
    location / { try_files \$uri \$uri/ =404; }
    location /files/ { autoindex on; }
    location /img { alias $(pwd)/html/files/; }
    location /api/ { proxy_pass http://127.0.0.1:$UP/; }
    location /apix { proxy_pass http://127.0.0.1:$UP/; }
    location = /r302 { return 302 /; }
    location = /health { default_type text/plain; return 200 "ok\n"; }
    location = /gone { return 410; }
    location ~* \.(gif|jpe?g)$ { return 200 "regex\n"; }
    location ~ ^/redos/(a|aa|aaa|a?a?a?)+b$ { return 200 "redos\n"; }
    location ^~ /pics/ { return 200 "noregex\n"; }
    location /gz/ { alias $TMP/; gzip on; gzip_types text/css; gzip_vary on; }
    location /old/ { return 301 /; }
    location /private/ { alias $TMP/up/; auth_basic "smoke"; auth_basic_user_file $TMP/users; }
    location = /cat { root $TMP/site; try_files /q/\$args.html =404; }
    location /q/ { root $TMP/site; }
    location /secret/ { root $TMP/site; auth_basic "smoke"; auth_basic_user_file $TMP/users; }
    location /ls/ { alias $TMP/ls/; autoindex on; }
    location = /nocontent { return 204 "must not be sent"; }
    location = /reset { return 205 "must not be sent"; }
    location = /sn { return 200 "\$server_name\n"; }
    location ~ ^/zz|\.bak$ { return 200 "alt\n"; }
    location /up2/ { proxy_pass http://127.0.0.1:$UP/; add_header X-Smoke proxied; }
    location /secret2/ { root $TMP/site; auth_basic "smoke2"; auth_basic_user_file $TMP/users; error_page 401 /e401.html; }
    location = /e401.html { root $TMP/site; }
    location /secret3/ { root $TMP/site; auth_basic "smoke3\\\\"; auth_basic_user_file $TMP/users; }
    location /p405/ { root $TMP/site; error_page 405 /e405.html; }
    location = /e405.html { root $TMP/site; }
    location /cyc/ { try_files /nope \$uri; }
    location ~ "^/re/\d+\$" { return 200 "re\n"; }
    location ~ ^/admin\$ { return 200 "admin\n"; }
    location ~ ^/px/[[:digit:]]+\$ { return 200 "posix\n"; }
    location = /ru { return 200 "\$request_uri\n"; }
    location ~ ^/capr/([a-z]+)/([0-9]+)\$ { return 200 "[\$2][\$1][\$3]\n"; }
    location ~ ^/capt/(.*)\$ { try_files /files/\$1 =404; }
    location ~ ^/capp/(.*)\$ { proxy_pass http://127.0.0.1:$UP/\$1; }
    location ~ ^/capl/(a|ab)(c|bcd)(.*?)(d*)\$ { return 302 /x/\$1-\$2-\$3-\$4; }
    proxy_set_header X-Srv srv;
    location /hdr/ {
      proxy_pass http://127.0.0.1:$UP/;
      proxy_set_header Authorization "";
      proxy_set_header X-Real-IP \$remote_addr;
      proxy_set_header Host \$host;
      proxy_set_header X-Fwd \$proxy_add_x_forwarded_for;
    }
    location /badhost/ { proxy_pass http://127.0.0.1:$UP/; proxy_set_header Host "*.wild.test"; }
    location /loop/ { proxy_pass http://127.0.0.1:$LOOPPORT; }
    error_page 404 /404.html;
  }
  server { listen 127.0.0.1:$LOOPPORT; location / { proxy_pass http://127.0.0.1:$PORT; } }
  server { listen 127.0.0.1:$PORT; server_name *.vhost.test; return 200 "vhost \$host\n"; }
  server {
    listen 127.0.0.1:$PORT; server_name acl.test; root $TMP/acl;
    deny all;
    location /open/ { allow 127.0.0.1; deny all; }
    location /no/ { deny 127.0.0.1; allow all; }
    location /closed/ { }
    location /mixed/ { allow 10.0.0.0/8; allow ::1; }
    location /net/ { allow 127.0.0.0/8; deny all; }
    location /net2/ { allow 10.0.0.0/8; deny all; }
    location = /tf { allow all; try_files /closed/\$args /open/a.txt; }
    location /idx/ { allow all; }
    location = /idx/index.html { }
    location /ep/ { allow all; error_page 404 /closed/e.html; }
    location /c403/ { error_page 403 /closed/e.html; }
    location /c403b/ { error_page 403 /open/e403.html; }
    location /both/ { deny 127.0.0.1; allow all; auth_basic "acl"; auth_basic_user_file $TMP/users; }
    location = /ret { return 200 "return before access\n"; }
  }
  server { listen 127.0.0.1:$PORT; server_name *.a.vhost.test; return 200 "deep\n"; }
  server {
    listen 127.0.0.1:$TLSPORT ssl; server_name localhost; root $(pwd)/html;
    ssl_certificate $TMP/ec.crt; ssl_certificate_key $TMP/ec.key;
    location = /scheme { return 200 "\$scheme\n"; }
  }
  server {
    listen 127.0.0.1:$TLSPORT ssl; server_name rsa.test;
    ssl_certificate $TMP/rsa.crt; ssl_certificate_key $TMP/rsa.key;
    return 200 "rsa\n";
  }
}
CONF
"$BIN" -t -c "$TMP/t.conf" 2>/dev/null || { echo "FAIL config test"; exit 1; }
"$BIN" -c "$TMP/t.conf" 2>"$TMP/err.log" & SRV=$!
i=0; until curl -s -o /dev/null "http://127.0.0.1:$PORT/health"; do i=$((i+1)); [ $i -gt 100 ] && { echo "server did not start"; cat "$TMP/err.log"; exit 1; }; sleep 0.05; done
sleep 0.3  # let the upstream start too
B="http://127.0.0.1:$PORT"
fail=0
check() { # name expected actual
  if [ "$2" = "$3" ]; then echo "ok   $1"; else echo "FAIL $1: expected [$2] got [$3]"; fail=1; fi
}
code() { curl -s -o /dev/null -w "%{http_code}" "$@"; }
raw()  { printf "$1" | nc -w 2 127.0.0.1 $PORT | head -1 | tr -d '\r' | cut -d' ' -f2; }
check "index"              200 "$(code $B/)"
check "file body"          "hello from leannginx" "$(curl -s $B/files/hello.txt)"
check "json mime"          "application/json" "$(curl -s -o /dev/null -w '%{content_type}' $B/files/data.json)"
check "autoindex"          200 "$(code $B/files/)"
check "dir redirect"       301 "$(code $B/files/sub%20dir)"
check "custom 404"         404 "$(code $B/nope)"
check "custom 404 body"    1 "$(curl -s $B/nope | grep -c 'error_page 404')"
check "return text"        "ok" "$(curl -s $B/health)"
check "return 410"         410 "$(code $B/gone)"
check "return 301"         301 "$(code $B/old/x)"
check "alias"              "hello from leannginx" "$(curl -s $B/img/hello.txt)"
check "alias traversal"    404 "$(code --path-as-is "$B/img../conf/nginx.conf")"
check "dotdot"             400 "$(code --path-as-is "$B/../../etc/passwd")"
check "encoded dotdot"     400 "$(code --path-as-is "$B/files/%2e%2e/%2e%2e/%2e%2e/etc/passwd")"
check "encoded NUL"        400 "$(code "$B/a%00b")"
check "double-encoded path" 404 "$(code --path-as-is "$B/%2566iles/hello.txt")"
check "double-encoded dotdot" 404 "$(code --path-as-is "$B/x/%252e%252e/files/hello.txt")"
check "range"              "from" "$(curl -s -r 6-9 $B/files/hello.txt)"
check "range 416"          416 "$(code -r 999- $B/files/hello.txt)"
ET=$(curl -s -I $B/files/hello.txt | tr -d '\r' | awk -F': ' 'tolower($1)=="etag"{print $2}')
check "etag 304"           304 "$(code -H "If-None-Match: $ET" $B/files/hello.txt)"
LM=$(curl -s -I $B/files/hello.txt | tr -d '\r' | awk -F': ' 'tolower($1)=="last-modified"{print $2}')
check "if-modified-since"  304 "$(code -H "If-Modified-Since: $LM" $B/files/hello.txt)"
check "HEAD no body"       0 "$(curl -s -I $B/ | sed '1,/^\r$/d' | wc -c | tr -d ' ')"
check "POST static 405"    405 "$(code -X POST -d a=1 $B/)"
check "413"                413 "$(head -c 2000000 /dev/zero | curl -s -o /dev/null -w '%{http_code}' -X POST --data-binary @- $B/)"
check "binary intact"      ok "$(curl -s $B/files/random.bin | cmp -s - html/files/random.bin && echo ok)"
check "proxy"              "from upstream" "$(curl -s $B/api/u.txt)"
check "vhost wildcard"     "vhost www.vhost.test" "$(curl -s -H 'Host: www.vhost.test' $B/)"
check "no Host 1.1"        400 "$(raw 'GET / HTTP/1.1\r\n\r\n')"
check "CL+TE"              400 "$(raw 'POST / HTTP/1.1\r\nHost: a\r\nContent-Length: 1\r\nTransfer-Encoding: chunked\r\n\r\n0\r\n\r\n')"
check "space before colon" 400 "$(raw 'GET / HTTP/1.1\r\nHost : a\r\n\r\n')"
check "HTTP/2.0"           505 "$(raw 'GET / HTTP/2.0\r\nHost: a\r\n\r\n')"
check "pipelining"         2 "$(printf 'GET /health HTTP/1.1\r\nHost: a\r\n\r\nGET /health HTTP/1.1\r\nHost: a\r\nConnection: close\r\n\r\n' | nc -w 2 127.0.0.1 $PORT | grep -c '^HTTP/1.1 200')"
check "keep-alive reuse"   "1 0 0" "$(curl -s -o /dev/null -o /dev/null -o /dev/null -w '%{num_connects} ' $B/ $B/health $B/files/hello.txt | sed 's/ $//')"
check "header too large"   431 "$(python3 -c "print('GET / HTTP/1.1\r\nHost: a\r\nX: ' + 'a'*40000 + '\r\n\r\n', end='')" | nc -w 2 127.0.0.1 $PORT | head -1 | cut -d' ' -f2)"
check "parallel x500"      "500" "$(seq 500 | xargs -P 50 -I{} curl -s -o /dev/null -w '%{http_code}\n' $B/files/random.bin | grep -c 200)"
T="https://localhost:$TLSPORT"
check "https file"         "hello from leannginx" "$(curl -s --cacert "$TMP/ec.crt" $T/files/hello.txt)"
check "https scheme"       "https" "$(curl -s --cacert "$TMP/ec.crt" $T/scheme)"
check "https SNI + RSA"    "rsa" "$(curl -s --cacert "$TMP/rsa.crt" --resolve rsa.test:$TLSPORT:127.0.0.1 https://rsa.test:$TLSPORT/)"
check "https TLS 1.3"      "TLSv1.3" "$(echo | openssl s_client -connect 127.0.0.1:$TLSPORT -servername localhost 2>/dev/null | awk '/^ *Protocol *:/{p=$NF} /^New, TLSv1\.[0-9],/{n=$2} END{sub(",","",n); print (p!="" ? p : n)}')"
check "https P-256 share"  0 "$(echo | openssl s_client -connect 127.0.0.1:$TLSPORT -servername localhost -groups P-256 >/dev/null 2>&1; echo $?)"
check "https rejects 1.2"  1 "$(echo | openssl s_client -connect 127.0.0.1:$TLSPORT -tls1_2 2>&1 | grep -c 'alert protocol version')"
check "https binary"       ok "$(curl -s --cacert "$TMP/ec.crt" $T/files/random.bin | cmp -s - html/files/random.bin && echo ok)"
check "https keep-alive"   "1 0" "$(curl -s --cacert "$TMP/ec.crt" -o /dev/null -o /dev/null -w '%{num_connects} ' $T/ $T/files/data.json | sed 's/ $//')"
# The client asks for a KeyUpdate (s_client's "K": update_requested) between two requests on one
# connection: LeanTLS answers with its own KeyUpdate (RFC 9846 4.7.3) and both answers arrive (R73).
KU=$( (printf 'GET /scheme HTTP/1.1\r\nHost: localhost\r\n\r\n'; sleep 0.5; echo K; sleep 0.5; printf 'GET /scheme HTTP/1.1\r\nHost: localhost\r\nConnection: close\r\n\r\n'; sleep 1) | openssl s_client -connect 127.0.0.1:$TLSPORT -servername localhost -msg 2>&1)
check "https KeyUpdate answered, both answers" "2 1" "$(echo "$KU" | grep -c '^HTTP/1.1 200') $(echo "$KU" | grep -c '^<<< .*KeyUpdate' | awk '{print ($1>0)}')"
check "plain HTTP on TLS"  400 "$(code http://127.0.0.1:$TLSPORT/)"
check "gzip encoding"      gzip "$(curl -s -o /dev/null -D - -H 'Accept-Encoding: gzip' $B/gz/page.html | tr -d '\r' | awk -F': ' 'tolower($1)=="content-encoding"{print $2}')"
check "gzip roundtrip"     ok "$(curl -s --compressed $B/gz/page.html | cmp -s - "$TMP/page.html" && echo ok)"
check "gzip off by default" "" "$(curl -s -o /dev/null -D - -H 'Accept-Encoding: gzip' $B/files/hello.txt | grep -i content-encoding)"
check "gzip not for ranges" "" "$(curl -s -o /dev/null -D - -r 0-5 -H 'Accept-Encoding: gzip' $B/gz/page.html | grep -i content-encoding)"
check "206 carries the Vary of the 200 (RFC 9110 15.3.7)" "Accept-Encoding" "$(curl -s -o /dev/null -D - -r 0-5 -H 'Accept-Encoding: gzip' $B/gz/page.html | tr -d '\r' | awk -F': ' 'tolower($1)=="vary"{print $2}')"
touch -d "@$(( $(date +%s) + 3600 ))" "$TMP/fresh.html" 2>/dev/null || touch "$TMP/fresh.html"
check "weak ETag for a file changed this second, strong for an older one" "W/ \"" "$(curl -s -o /dev/null -D - $B/gz/fresh.html | tr -d '\r' | awk -F': ' 'tolower($1)=="etag"{print substr($2,1,2)}') $(curl -s -o /dev/null -D - $B/files/hello.txt | tr -d '\r' | awk -F': ' 'tolower($1)=="etag"{print substr($2,1,1)}')"
check "OPTIONS ignores If-Match, GET does not (RFC 9110 13.2.1)" "200 412" "$(code -X OPTIONS -H 'If-Match: "x"' $B/health) $(code -H 'If-Match: "x"' $B/health)"
check "regex location"     "regex" "$(curl -s $B/a/b/C.JPG)"
check "^~ beats regex"     "noregex" "$(curl -s $B/pics/x.gif)"
# ReDoS: an ambiguous operator regex against a long crafted input must stay bounded.
# 4000 'a's with no trailing 'b' is the worst case for `(a|aa|aaa|a?a?a?)+b`; the
# derivative matcher does constant work per byte, so this returns at once (404, no match).
REDOS_URI="/redos/$(printf 'a%.0s' $(seq 1 4000))"
check "regex no ReDoS"     404 "$(code --max-time 5 "$B$REDOS_URI")"
check "auth required"      401 "$(code $B/private/u.txt)"
check "auth ok"            "from upstream" "$(curl -s -u smoke:hunter2 $B/private/u.txt)"
check "auth wrong password" 401 "$(code -u smoke:hunter3 $B/private/u.txt)"
# a 16 kB password must be refused at once, not hashed (SHA-256-crypt is quadratic in its length)
check "auth huge password" 401 "$(code -m 5 -u "smoke:$(head -c 16000 /dev/zero | tr '\0' a)" $B/private/u.txt)"
check "try_files via own location" "games" "$(curl -s "$B/cat?games")"
check "try_files no auth bypass" 401 "$(code --path-as-is "$B/cat?../secret/s")"
check "try_files oracle: exists"   401 "$(code --path-as-is "$B/cat?../secret/s")"
check "try_files oracle: absent"   401 "$(code --path-as-is "$B/cat?../secret/nope")"
check "try_files bypass, creds"  "secret page" "$(curl -s -u smoke:hunter2 --path-as-is "$B/cat?../secret/s")"
check "names are case-exact"     404 "$(code "$B/SECRET/s.html")"
check "autoindex link encoded"   1 "$(curl -s $B/ls/ | grep -c 'href="javascript%3Aalert(1)"')"
check "proxy refuses ..;"         400 "$(code --path-as-is "$B/api/..;/x")"
check "proxy sends routed path"  "from upstream" "$(curl -s --path-as-is "$B/files/..%2Fapi/u.txt")"
# RFC MUST + fail-loud fixes
ALLOW=$(raw 'POST / HTTP/1.1\r\nHost: a\r\n\r\n'; printf '' )
check "405 has Allow"          1   "$(printf 'POST /files/hello.txt HTTP/1.1\r\nHost: a\r\nConnection: close\r\n\r\n' | nc -w 2 127.0.0.1 $PORT | tr -d '\r' | grep -ic '^Allow: GET, HEAD$')"
check "unknown method 501"     "501 501" "$(code -X PURGE $B/) $(raw 'get / HTTP/1.1\r\nHost: a\r\nConnection: close\r\n\r\n')"
check "known method 405"       "405 405" "$(code -X DELETE $B/files/hello.txt) $(code -X PATCH $B/)"
check "unknown method, auth first" 401 "$(code -X PURGE $B/secret/x)"
# the request line alone is refused: answered before the head is complete (no 60 s wait)
check "HTTP/0.9 line 400 at once" 400 "$(raw 'GET /health\r\n')"
check "bad version at once"    505 "$(raw 'GET / HTTP/2.0\r\n')"
check "bad line after CRLFs"   400 "$(raw '\r\n\r\nGET  / HTTP/1.1\r\n')"
check "no 100 to HTTP/1.0"     0   "$(printf 'POST /files/hello.txt HTTP/1.0\r\nHost: a\r\nExpect: 100-continue\r\nContent-Length: 3\r\n\r\nabc' | nc -w 2 127.0.0.1 $PORT | grep -c '100 Continue')"
check "100 to HTTP/1.1"        1   "$(printf 'POST /files/hello.txt HTTP/1.1\r\nHost: a\r\nExpect: 100-continue\r\nContent-Length: 3\r\n\r\n' | nc -w 2 127.0.0.1 $PORT | grep -c '100 Continue')"
# -t must reject security-relevant unsupported directives
rejconf() { printf 'http{server{listen 127.0.0.1:%d;%s}}\n' "$PORT" "$1" > "$TMP/rej.conf"; "$BIN" -t -c "$TMP/rej.conf" >/dev/null 2>&1; echo $?; }
check "accept proxy_set_header" 0 "$(rejconf 'proxy_set_header X-Forwarded-For "";')"
check "reject user"            1 "$(printf 'user nginx;\nhttp{server{listen 127.0.0.1:%d;}}\n' "$PORT" > "$TMP/rej.conf"; "$BIN" -t -c "$TMP/rej.conf" >/dev/null 2>&1; echo $?)"
check "reject add_header always" 1 "$(rejconf 'add_header X-Frame-Options DENY always;')"
check "accept add_header (2-arg)" 0 "$(rejconf 'add_header X-Frame-Options DENY;')"
check "HTTP/1.1 needs Host"    400 "$(raw 'GET http://a/ HTTP/1.1\r\n\r\n')"
check "reject proxy URI in regex" 1 "$(printf 'http{server{listen 127.0.0.1:%d;location ~ /api {proxy_pass http://127.0.0.1:1/v2/;}}}\n' "$PORT" > "$TMP/rej.conf"; "$BIN" -t -c "$TMP/rej.conf" >/dev/null 2>&1; echo $?)"
check "accept proxy URI in prefix" 0 "$(printf 'http{server{listen 127.0.0.1:%d;location /api/ {proxy_pass http://127.0.0.1:1/v2/;}}}\n' "$PORT" > "$TMP/rej.conf"; "$BIN" -t -c "$TMP/rej.conf" >/dev/null 2>&1; echo $?)"
check "access log"         1 "$(grep -c '"GET /files/hello.txt HTTP/1.1" 200 21' "$TMP/access.log" | awk '{print ($1>0)}')"
# spec-review fixes (2026-11-29)
check "204 has no body"    "204 200" "$(printf 'GET /nocontent HTTP/1.1\r\nHost: localhost\r\n\r\nGET /health HTTP/1.1\r\nHost: localhost\r\nConnection: close\r\n\r\n' | nc -w 3 127.0.0.1 $PORT | tr -d '\r' | grep '^HTTP/1.1' | cut -d' ' -f2 | tr '\n' ' ' | sed 's/ $//')"
check "416 is framed"      "ok" "$(H=$(curl -s --max-time 3 -D - -o /dev/null -r 99999999- $B/files/hello.txt | tr -d '\r' | grep -i '^content-length:' | cut -d' ' -f2); N=$(curl -s --max-time 3 -o /dev/null -w '%{size_download}' -r 99999999- $B/files/hello.txt); [ "$H" = "$N" ] && echo ok)"
check "server_name not Host" "localhost" "$(curl -s -H 'Host: evil.example' $B/sn)"
check "regex alt anchors"  "alt" "$(curl -s $B/x/file.bak)"
check "longest wildcard"   "deep" "$(curl -s -H 'Host: x.a.vhost.test' $B/)"
printf 'http { server { listen 127.0.0.1:%s; return 204 x; add_header Content-Length 0; } }\n' $PORT > "$TMP/bad1.conf"
check "reject framing add_header" "1" "$("$BIN" -t -c "$TMP/bad1.conf" >/dev/null 2>&1; echo $?)"
printf 'http { server { listen 127.0.0.1:%s; server_name www.example.*; } }\n' $PORT > "$TMP/bad2.conf"
check "reject trailing wildcard" "1" "$("$BIN" -t -c "$TMP/bad2.conf" >/dev/null 2>&1; echo $?)"
printf 'http { server { listen 127.0.0.1:%s; location ~ \\bfoo { return 200; } } }\n' $PORT > "$TMP/bad3.conf"
check "reject unknown regex escape" "1" "$("$BIN" -t -c "$TMP/bad3.conf" >/dev/null 2>&1; echo $?)"
# Main.lean decisions moved into the pure layer (serveRequest, frame, proxy heads), 2026-11-30
check "proxy chunked decoded"  "hello chunked" "$(curl -s $B/up2/chunked)"
check "proxy chunked: re-chunked" 1 "$(curl -s -D - -o /dev/null $B/up2/chunked | grep -ci '^transfer-encoding: chunked')"
check "proxy 1xx then final"   "200 ok" "$(curl -s -w '%{http_code} ' -o "$TMP/o" $B/up2/interim; cat "$TMP/o")"
check "proxy conflicting CL"   502 "$(code $B/up2/dupcl)"
check "proxy relays CL bytes"  "abc" "$(printf 'GET /up2/extra HTTP/1.0\r\nHost: a\r\n\r\n' | nc -w 3 127.0.0.1 $PORT | sed '1,/^\r$/d')"
check "proxy reset: one head"  1 "$(printf 'GET /up2/reset HTTP/1.1\r\nHost: a\r\n\r\n' | nc -w 3 127.0.0.1 $PORT | grep -ac '^HTTP/1')"
check "proxy add_header"       "proxied" "$(curl -s -D - -o /dev/null $B/up2/u.txt | tr -d '\r' | awk -F': ' 'tolower($1)=="x-smoke"{print $2}')"
check "error_page 401"         "401 custom 401" "$(curl -s -w '%{http_code} ' -o "$TMP/o" $B/secret2/x; cat "$TMP/o")"
check "error_page 401 challenge" 1 "$(curl -s -D - -o /dev/null $B/secret2/x | grep -ci '^www-authenticate: Basic realm="smoke2"')"
# RFC 9110 §11.5: a realm ending in a backslash is sent as a quoted-pair, not as an escaped quote
check "realm backslash quoted" 1 "$(curl -s -D - -o /dev/null $B/secret3/x | tr -d '\r' | grep -cF 'WWW-Authenticate: Basic realm="smoke3\\"')"
# RFC 9110 §5.6.1.2: empty list elements in Connection are ignored; RFC 9112 §3.2.2: an https
# target is accepted, but on a plain-HTTP connection it is misdirected (RFC 9110 §7.4: 421, R38)
check "Connection empty elems" "close" "$(printf 'GET /health HTTP/1.1\r\nHost: a\r\nConnection: , ,close,\r\n\r\n' | nc -w 3 127.0.0.1 $PORT | tr -d '\r' | awk -F': ' 'tolower($1)=="connection"{print $2}')"
check "https target plain 421" 421 "$(printf 'GET https://a/health HTTP/1.1\r\nHost: a\r\n\r\n' | nc -w 3 127.0.0.1 $PORT | head -1 | cut -d' ' -f2)"
R405=$(printf 'POST /p405/x HTTP/1.1\r\nHost: a\r\nContent-Length: 0\r\nConnection: close\r\n\r\n' | nc -w 3 127.0.0.1 $PORT | tr -d '\r')
check "error_page 405 Allow"   "405 1 1" "$(echo "$R405" | head -1 | cut -d' ' -f2) $(echo "$R405" | grep -c '^Allow: GET, HEAD$') $(echo "$R405" | grep -c 'custom 405')"
check "redirect cycle 500"     500 "$(code "$B/cyc/a%0d%0aINJECTED")"
check "error log escaped"      "0 1" "$(grep -c '^INJECTED' "$TMP/err.log") $(grep -c 'x0D.x0AINJECTED' "$TMP/err.log" | awk '{print ($1>0)}')"
# issue #8: redirects are relative, so the client's Host never reaches Location; malformed Host is 400
check "relative redirect"      "/files/sub%20dir/" "$(curl -s -D - -o /dev/null -H 'Host: evil.example.com' $B/files/sub%20dir | tr -d '\r' | awk -F': ' 'tolower($1)=="location"{print $2}')"
check "return 301 relative"    "/" "$(curl -s -D - -o /dev/null -H 'Host: evil.example.com' $B/old/x | tr -d '\r' | awk -F': ' 'tolower($1)=="location"{print $2}')"
check "Host bad port 400"      400 "$(code -H 'Host: example.com:notaport' $B/)"
check "Host bad brackets 400"  "400 400 400" "$(code -H 'Host: [foo]bar' $B/) $(code -H 'Host: [::1' $B/) $(code -H 'Host: []' $B/)"
check "Host ok forms 200"      "200 200 200" "$(code -H 'Host: a.example:8080' $B/) $(code -H 'Host: a.example.' $B/) $(code -H 'Host: [::1]:80' $B/)"
check "accept absolute_redirect" 0 "$(printf 'http{absolute_redirect off;server_name_in_redirect on;server{listen 127.0.0.1:%d;}}\n' "$PORT" > "$TMP/rej.conf"; "$BIN" -t -c "$TMP/rej.conf" >/dev/null 2>&1; echo $?)"
# feat stream (R48-R54): ranges, multipart, nginx compatibility, proxy URI part, -t warnings
check "Range unit any case"    "from" "$(curl -s -H 'Range: Bytes=6-9' $B/files/hello.txt)"
check "Range with spaces"      "from" "$(curl -s -H 'Range: bytes= 6-9' $B/files/hello.txt)"
check "multipart ranges 206"   "206 multipart/byteranges" "$(curl -s -o /dev/null -w '%{http_code} %{content_type}' -H 'Range: bytes=0-1,6-9' $B/files/hello.txt | cut -d';' -f1)"
check "multipart parts"        "2 1" "$(curl -s -H 'Range: bytes=0-1,6-9' $B/files/hello.txt | tr -d '\r' | grep -c '^Content-Range: bytes') $(curl -s -H 'Range: bytes=0-1,6-9' $B/files/hello.txt | tr -d '\r' | grep -c -- '--00000000000000000[0-9]*--$')"
check "overlapping ranges: whole file" 200 "$(code -H 'Range: bytes=0-20,0-20' $B/files/hello.txt)"
check "fragment dropped"       "hello from leannginx" "$(printf 'GET /files/hello.txt#frag HTTP/1.1\r\nHost: x\r\nConnection: close\r\n\r\n' | nc -w 2 127.0.0.1 $PORT | tail -1)"
check "302 reason phrase"      "Moved Temporarily" "$(curl -s -D - -o /dev/null $B/r302 | head -1 | tr -d '\r' | cut -d' ' -f3-)"
check "416 page with Content-Range" "416 1" "$(code -r 999- $B/files/hello.txt) $(curl -s -D - -o /dev/null -r 999- $B/files/hello.txt | grep -ci '^content-range: bytes \*/')"
check "-t warns: keepalive_requests" 1 "$(printf 'http{keepalive_requests 10;server{listen 127.0.0.1:%d;}}\n' "$PORT" > "$TMP/w.conf"; "$BIN" -t -c "$TMP/w.conf" 2>&1 | grep -c 'keepalive_requests.*no effect')"
check "-t warns: ssl_protocols" 1 "$(printf 'http{ssl_protocols TLSv1.3;server{listen 127.0.0.1:%d;}}\n' "$PORT" > "$TMP/w.conf"; "$BIN" -t -c "$TMP/w.conf" 2>&1 | grep -c 'ssl_protocols.*no effect')"
check "-t refuses named location" 1 "$(printf 'http{server{listen 127.0.0.1:%d;location @x {return 200;}}}\n' "$PORT" > "$TMP/w.conf"; "$BIN" -t -c "$TMP/w.conf" >/dev/null 2>&1; echo $?)"
check "-t refuses nested location" 1 "$(printf 'http{server{listen 127.0.0.1:%d;location /a/ {location /a/b {}}}}\n' "$PORT" > "$TMP/w.conf"; "$BIN" -t -c "$TMP/w.conf" >/dev/null 2>&1; echo $?)"
check "-t refuses regex server_name" 1 "$(printf 'http{server{listen 127.0.0.1:%d;server_name ~^w+$;}}\n' "$PORT" > "$TMP/w.conf"; "$BIN" -t -c "$TMP/w.conf" >/dev/null 2>&1; echo $?)"
check "-t refuses error_page =code" 1 "$(printf 'http{server{listen 127.0.0.1:%d;error_page 404 =200 /x;}}\n' "$PORT" > "$TMP/w.conf"; "$BIN" -t -c "$TMP/w.conf" >/dev/null 2>&1; echo $?)"
check "-t refuses limit_req_zone with worker_processes 2" 1 "$(printf 'worker_processes 2;http{limit_req_zone $binary_remote_addr zone=z:1m rate=1r/s;server{listen 127.0.0.1:%d;}}\n' "$PORT" > "$TMP/w.conf"; "$BIN" -t -c "$TMP/w.conf" >/dev/null 2>&1; echo $?)"
check "proxy URI part: off-by-slash refused" 400 "$(code --path-as-is $B/apix../admin)"
check "proxy URI part: normal path"  "from upstream" "$(curl -s $B/apix/u.txt)"
check "chunked upstream re-chunked" 1 "$(curl -s -D - -o /dev/null $B/api/chunked | grep -ci '^transfer-encoding: chunked')"
check "cut-short chunked upstream: incomplete" 18 "$(curl -s -o /dev/null $B/api/badchunk; echo $?)"


# second review fixes (2026-11-30): config lexer, request parsing, regex, gzip, ranges, auth
check "quoted regex escape"    "re 404" "$(curl -s $B/re/42) $(code $B/re/d)"
check "regex \$ before final LF" "admin" "$(curl -s "$B/admin%0A")"
check "regex \$ not before 2 LF" 404 "$(code "$B/admin%0A%0A")"
check "POSIX class"            "posix 404" "$(curl -s $B/px/123) $(code $B/px/12a)"
check "request_uri origin form" "/ru?x" "$(printf 'GET http://127.0.0.1/ru?x HTTP/1.1\r\nHost: evil.example\r\nConnection: close\r\n\r\n' | nc -w 3 127.0.0.1 $PORT | sed '1,/^\r$/d' | tr -d '\r\n')"
check "duplicate Authorization" 400 "$(raw 'GET / HTTP/1.1\r\nHost: a\r\nAuthorization: Basic eDp5\r\nAuthorization: Basic eTp6\r\n\r\n')"
check "gzip;q=0 refuses gzip"  "" "$(curl -s -o /dev/null -D - -H 'Accept-Encoding: gzip;q=0, *' $B/gz/page.html | grep -i content-encoding)"
check "invalid range 416 (as nginx)" 416 "$(code -H 'Range: bytes=20-10' $B/files/hello.txt)"
check "crypt rounds=1000 ok"   "from upstream" "$(curl -s -u 'r1000:the minimum number is still observed' $B/private/u.txt)"
check "crypt rounds=10 refused" 401 "$(code -u 'r10:the minimum number is still observed' $B/private/u.txt)"
check "reject duplicate location" 1 "$(rejconf 'location /a { } location /a { auth_basic x; }')"
check "reject body size in location" 1 "$(rejconf 'location /a { client_max_body_size 1k; }')"
# allow/deny (ngx_http_access_module), 2026-12-03
A="-H Host:acl.test"
check "allow 127.0.0.1; deny all"  "200 open page" "$(curl -s $A -w '%{http_code} ' -o "$TMP/o" $B/open/a.txt; cat "$TMP/o")"
check "deny 127.0.0.1"             403 "$(code $A $B/no/a.txt)"
check "server deny all inherited"  403 "$(code $A $B/closed/a.txt)"
check "location list replaces"     200 "$(code $A $B/mixed/a.txt)"
check "CIDR 127.0.0.0/8 / 10.0.0.0/8" "200 403" "$(code $A $B/net/a.txt) $(code $A $B/net2/a.txt)"
check "try_files into denied"      "403 403" "$(code $A "$B/tf?a.txt") $(code $A "$B/tf?nope.txt")"
check "try_files own fallback"     "open page" "$(curl -s $A "$B/tf?../open/a.txt" 2>/dev/null; true)"
check "index into denied"          403 "$(code $A $B/idx/)"
check "error_page into denied"     "404 0" "$(curl -s $A -w '%{http_code} ' -o "$TMP/o" $B/ep/missing; grep -c 'closed error page' "$TMP/o")"
check "403 error_page denied"      "403 0" "$(curl -s $A -w '%{http_code} ' -o "$TMP/o" $B/c403/a.txt; grep -c 'closed error page' "$TMP/o")"
check "403 error_page"             "403 custom 403" "$(curl -s $A -w '%{http_code} ' -o "$TMP/o" $B/c403b/a.txt; cat "$TMP/o")"
check "deny before auth_basic"     "403 403 0" "$(code $A $B/both/a.txt) $(code $A -u smoke:hunter2 $B/both/a.txt) $(curl -s $A -D - -o /dev/null $B/both/a.txt | grep -ci '^www-authenticate')"
check "return before access"       "return before access" "$(curl -s $A $B/ret)"
check "access: -t refuses bad CIDR" "1 1 1 1 1 1" "$(rejconf 'allow 10.0.0.0/33;') $(rejconf 'deny 300.1.1.1;') $(rejconf 'deny 1.2.3;') $(rejconf 'allow ::1/129;') $(rejconf 'allow 1:2:3:4:5:6:7:8:9;') $(rejconf 'deny 10.0.0.1 10.0.0.2;')"
check "access: -t accepts forms"   0 "$(rejconf 'allow 2001:db8::/32; allow ::ffff:10.0.0.0/104; allow unix:; deny 192.168.0.0/16; deny all;')"
check "access: host bits warn"     "0 1" "$(rejconf 'allow 10.1.2.3/8;') $(printf 'http{server{listen 127.0.0.1:%d;allow 10.1.2.3/8;}}\n' "$PORT" > "$TMP/rej.conf"; "$BIN" -t -c "$TMP/rej.conf" 2>&1 | grep -c 'low address bits of 10.1.2.3/8')"
# a regex location that can take URIs from a plain prefix with auth_basic: -t warns (not with ^~)
shadow() { printf 'http{server{listen 127.0.0.1:%d;location %s /v/ {auth_basic v;auth_basic_user_file u;} location ~ \\.png$ {}}}\n' "$PORT" "$1" > "$TMP/rej.conf"; "$BIN" -t -c "$TMP/rej.conf" 2>&1 | grep -c 'can match URIs under location'; }
check "-t warns: regex over auth prefix" "1 0" "$(shadow '') $(shadow '^~')"
check "access: not in main/limit_except" "1 1" "$(printf 'allow all;\nhttp{server{listen 127.0.0.1:%d;}}\n' "$PORT" > "$TMP/rej.conf"; "$BIN" -t -c "$TMP/rej.conf" >/dev/null 2>&1; echo $?) $(rejconf 'location /a { limit_except GET { deny all; } }')"
# proxy manners and proxy_set_header (WS2, 2026-12-03)
rejloop() { printf 'http{server{listen 127.0.0.1:%d;location / {proxy_pass %s;}}}\n' "$PORT" "$1" > "$TMP/rej.conf"; "$BIN" -t -c "$TMP/rej.conf" 2>&1; }
check "reject self proxy_pass" "1 1" "$(rejloop http://127.0.0.1:$PORT/ >/dev/null; echo $?) $(rejloop http://localhost:$PORT | grep -c 'points back at this server')"
check "accept proxy to other port" 0 "$(rejloop http://127.0.0.1:$UP/ >/dev/null; echo $?)"
check "runtime loop is 508"    508 "$(code --max-time 10 $B/loop/x)"
check "upstream sees Via"      1 "$(curl -s $B/up2/echo-headers | grep -c '^via: 1.1 lnginx-[0-9a-f]\{16\}$')"
check "client Via kept, ours last" "via: 1.0 front|via: 1.1 lnginx-" "$(curl -s -H 'Via: 1.0 front' $B/up2/echo-headers | grep '^via:' | cut -c1-16 | tr '\n' '|' | sed 's/|$//')"
check "no Via to the client"   0 "$(curl -s -D - -o /dev/null $B/up2/u.txt | grep -ci '^via:')"
H=$(curl -s -u smoke:hunter2 -H 'X-Real-IP: 6.6.6.6' -H 'X-Forwarded-For: 1.2.3.4' -H 'Host: myhost.test' $B/hdr/echo-headers)
check "set Authorization \"\" strips" 0 "$(echo "$H" | grep -c '^authorization:')"
check "set X-Real-IP remote_addr" "x-real-ip: 127.0.0.1" "$(echo "$H" | grep '^x-real-ip:')"
check "set Host \$host"        "host: myhost.test" "$(echo "$H" | grep '^host:')"
check "proxy_add_x_forwarded_for" "x-fwd: 1.2.3.4, 127.0.0.1" "$(echo "$H" | grep '^x-fwd:')"
check "set list replaces outer" "0 1" "$(echo "$H" | grep -c '^x-srv:') $(curl -s $B/up2/echo-headers | grep -c '^x-srv: srv$')"
check "default Host upstream"  "host: 127.0.0.1:$UP" "$(curl -s $B/up2/echo-headers | grep '^host:')"
check "set Host not an authority: upstream's own (R75)" "host: 127.0.0.1:$UP" "$(curl -s $B/badhost/echo-headers | grep '^host:')"
check "proxied target over 8192 bytes after encoding is 414, below forwarded (R74)" "414 fwd" "$(code "$B/api/$(printf '!%.0s' $(seq 1 3000))") $(c=$(code "$B/api/$(printf '!%.0s' $(seq 1 2000))"); [ "$c" != 414 ] && [ "$c" != 000 ] && echo fwd)"
check "reject set framing/conn/Via" "1 1 1" "$(rejconf 'location /a { proxy_set_header Content-Length 1; }') $(rejconf 'proxy_set_header Connection keep-alive;') $(rejconf 'proxy_set_header Via x;')"
check "reject set unknown var" 1 "$(rejconf 'proxy_set_header X-A \$nope;')"
check "OPTIONS Max-Forwards 0" "200 0" "$(curl -s -X OPTIONS -H 'Max-Forwards: 0' -w '%{http_code} ' -o "$TMP/o" $B/up2/echo-headers; wc -c < "$TMP/o" | tr -d ' ')"
check "OPTIONS Max-Forwards 5" "max-forwards: 4" "$(curl -s -X OPTIONS -H 'Max-Forwards: 5' $B/up2/echo-headers | grep '^max-forwards:')"
check "OPTIONS Max-Forwards bad" 400 "$(code -X OPTIONS -H 'Max-Forwards: x' $B/up2/echo-headers)"
check "OPTIONS forwarded"      "method: OPTIONS" "$(curl -s -X OPTIONS $B/up2/echo-headers | head -1)"
check "TRACE not proxied"      405 "$(code -X TRACE $B/up2/echo-headers)"
check "1xx relayed to 1.1"     "103 200" "$(printf 'GET /up2/interim HTTP/1.1\r\nHost: a\r\nConnection: close\r\n\r\n' | nc -w 3 127.0.0.1 $PORT | tr -d '\r' | grep '^HTTP/1' | cut -d' ' -f2 | tr '\n' ' ' | sed 's/ $//')"
check "no 1xx to HTTP/1.0"     "200" "$(printf 'GET /up2/interim HTTP/1.0\r\nHost: a\r\n\r\n' | nc -w 3 127.0.0.1 $PORT | tr -d '\r' | grep '^HTTP/1' | cut -d' ' -f2 | tr '\n' ' ' | sed 's/ $//')"
check "upstream 101 is 502"    502 "$(code $B/up2/switch)"
# chunked request bodies (RFC 9112 §6.1, §7.1; SpecChunked, R34)
TEC='Transfer-Encoding: chunked\r\n'
check "chunked POST proxied"   "cl=11 te=- body=hello world" "$(printf "POST /api/echo HTTP/1.1\r\nHost: a\r\n${TEC}Connection: close\r\n\r\n5\r\nhello\r\n6;x=\"y z\"\r\n world\r\n0\r\nX-T: 1\r\n\r\n" | nc -w 3 127.0.0.1 $PORT | sed '1,/^\r$/d')"
printf 'chunked upload from curl\n' > "$TMP/up.txt"
check "chunked POST (curl)"    "cl=25 te=- body=chunked upload from curl" "$(curl -s -H 'Transfer-Encoding: chunked' --data-binary @"$TMP/up.txt" $B/api/echo | tr -d '\n')"
check "chunked then GET"       "200 200" "$(printf "POST /health HTTP/1.1\r\nHost: a\r\n${TEC}\r\n3\r\nabc\r\n0\r\nX-T: 1\r\n\r\nGET /health HTTP/1.1\r\nHost: a\r\nConnection: close\r\n\r\n" | nc -w 3 127.0.0.1 $PORT | tr -d '\r' | grep '^HTTP/1.1' | cut -d' ' -f2 | tr '\n' ' ' | sed 's/ $//')"
check "chunked trailer not a header" "cl=1 te=- body=x" "$(printf "POST /api/echo HTTP/1.1\r\nHost: a\r\n${TEC}Connection: close\r\n\r\n1\r\nx\r\n0\r\nContent-Length: 5\r\nTransfer-Encoding: gzip\r\n\r\n" | nc -w 3 127.0.0.1 $PORT | sed '1,/^\r$/d')"
check "chunked bad size 400"   400 "$(raw "POST /health HTTP/1.1\r\nHost: a\r\n${TEC}\r\nzz\r\nhello\r\n0\r\n\r\n")"
check "chunked bare LF 400"    400 "$(raw "POST /health HTTP/1.1\r\nHost: a\r\n${TEC}\r\n5\nhello\r\n0\r\n\r\n")"
check "chunked 17 digits 400"  400 "$(raw "POST /health HTTP/1.1\r\nHost: a\r\n${TEC}\r\n00000000000000001\r\nx\r\n0\r\n\r\n")"
check "TE gzip, chunked 501"   501 "$(raw 'POST /health HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: gzip, chunked\r\n\r\n0\r\n\r\n')"
check "TE chunked, gzip 400"   400 "$(raw 'POST /health HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: chunked, gzip\r\n\r\n0\r\n\r\n')"
check "TE on HTTP/1.0 400"     400 "$(raw "POST /health HTTP/1.0\r\n${TEC}\r\n0\r\n\r\n")"
check "chunked 413 (declared)" 413 "$(raw "POST /health HTTP/1.1\r\nHost: a\r\n${TEC}\r\n200000\r\n")"
check "chunked 413 (data)"     413 "$(head -c 2000000 /dev/zero | curl -s -o /dev/null -w '%{http_code}' -H 'Transfer-Encoding: chunked' --data-binary @- $B/api/echo)"
check "chunked 400 closes"     1 "$(printf "POST /health HTTP/1.1\r\nHost: a\r\n${TEC}\r\n5\nhello\r\n0\r\n\r\nGET /health HTTP/1.1\r\nHost: a\r\n\r\n" | nc -w 3 127.0.0.1 $PORT | grep -c '^HTTP/1.1')"
check "proxy HTTP/1.0 + TE 502" 502 "$(code $B/up2/chunked10)"
# the connection loop (connStep, R42): where the next request starts, smuggling attempts
st() { nc -w 3 127.0.0.1 $PORT | tr -d '\r' | grep -ao 'HTTP/1\.1 [0-9][0-9][0-9]' | cut -d' ' -f2 | tr '\n' ' ' | sed 's/ $//'; }
SMUG='GET /gone HTTP/1.1\r\nHost: a\r\nConnection: close\r\n\r\n'
SLEN=$(printf "$SMUG" | wc -c | tr -d ' ')
check "pipelined in order"     "200 410 200" "$(printf 'GET /health HTTP/1.1\r\nHost: a\r\n\r\nGET /gone HTTP/1.1\r\nHost: a\r\n\r\nGET /health HTTP/1.1\r\nHost: a\r\nConnection: close\r\n\r\n' | st)"
check "CL body is not a request" "200 200" "$(printf "POST /health HTTP/1.1\r\nHost: a\r\nContent-Length: $SLEN\r\n\r\n${SMUG}GET /health HTTP/1.1\r\nHost: a\r\nConnection: close\r\n\r\n" | st)"
check "CL body read later"     "200 410" "$( (printf 'POST /health HTTP/1.1\r\nHost: a\r\nContent-Length: 3\r\n\r\n'; sleep 0.3; printf 'abcGET /gone HTTP/1.1\r\nHost: a\r\nConnection: close\r\n\r\n') | st)"
check "chunked body is not a request" "200 200" "$(printf "POST /health HTTP/1.1\r\nHost: a\r\n${TEC}\r\n$(printf '%x' $SLEN)\r\n${SMUG}\r\n0\r\n\r\nGET /health HTTP/1.1\r\nHost: a\r\nConnection: close\r\n\r\n" | st)"
check "CL+TE closes"           "400" "$(printf "POST /health HTTP/1.1\r\nHost: a\r\nContent-Length: $SLEN\r\n${TEC}\r\n0\r\n\r\n${SMUG}" | st)"
check "TE+CL closes"           "400" "$(printf "POST /health HTTP/1.1\r\nHost: a\r\n${TEC}Content-Length: 5\r\n\r\n0\r\n\r\n${SMUG}" | st)"
check "two CLs closes"         "400" "$(printf "POST /health HTTP/1.1\r\nHost: a\r\nContent-Length: 0\r\nContent-Length: $SLEN\r\n\r\n${SMUG}" | st)"
check "CL list/sign 400"       "400 400" "$(raw 'POST /health HTTP/1.1\r\nHost: a\r\nContent-Length: 3, 3\r\n\r\nabc') $(raw 'POST /health HTTP/1.1\r\nHost: a\r\nContent-Length: +3\r\n\r\nabc')"
check "equal CLs accepted"     "200 410" "$(printf "POST /health HTTP/1.1\r\nHost: a\r\nContent-Length: 3\r\nContent-Length: 3\r\n\r\nabc${SMUG}" | st)"
check "refusal mid-pipeline"   "200 400" "$(printf "GET /health HTTP/1.1\r\nHost: a\r\n\r\nPOST /health HTTP/1.1\r\nHost: a\r\nContent-Length: 1\r\n${TEC}\r\n0\r\n\r\n${SMUG}" | st)"
check "TE obs-fold 400"        "400" "$(printf "POST /health HTTP/1.1\r\nHost: a\r\nTransfer-Encoding:\r\n chunked\r\nContent-Length: 3\r\n\r\nabc${SMUG}" | st)"
# a malicious upstream cannot desync the client connection (RelaySt, R42)
check "upstream extra bytes dropped" "200 410" "$(printf "GET /up2/extra HTTP/1.1\r\nHost: a\r\n\r\n${SMUG}" | st)"
check "upstream short CL closes" "200" "$(printf "GET /up2/short HTTP/1.1\r\nHost: a\r\n\r\n${SMUG}" | st)"
check "upstream bad chunk closes" "200" "$(printf "GET /up2/badchunk HTTP/1.1\r\nHost: a\r\n\r\n${SMUG}" | st)"
check "upstream bad chunk: data before" "hello" "$(curl -s $B/up2/badchunk)"
check "upstream chunked: tail not relayed" "hello" "$(curl -s $B/up2/chunktail)"
# conditional requests, 421, small fixes (RFC 9110 §5.6.7, §7.4, §8.8.2.1, §13, §14.2, §15.3.6; RFC 9112 §3)
check "If-Match mismatch 412"  412 "$(code -H 'If-Match: "nope"' $B/files/hello.txt)"
check "If-Match ETag 200"      200 "$(code -H "If-Match: $ET" $B/files/hello.txt)"
check "If-Match * 200"         200 "$(code -H 'If-Match: *' $B/files/hello.txt)"
check "If-Unmodified-Since past 412" 412 "$(code -H 'If-Unmodified-Since: Thu, 01 Jan 1998 00:00:00 GMT' $B/files/hello.txt)"
check "If-Unmodified-Since now 200"  200 "$(code -H "If-Unmodified-Since: $LM" $B/files/hello.txt)"
check "If-Match beats IUS"     200 "$(code -H "If-Match: $ET" -H 'If-Unmodified-Since: Thu, 01 Jan 1998 00:00:00 GMT' $B/files/hello.txt)"
LM850=$(python3 -c "import email.utils,sys; print(email.utils.parsedate_to_datetime(sys.argv[1]).strftime('%A, %d-%b-%y %H:%M:%S GMT'))" "$LM")
LMASC=$(python3 -c "import email.utils,sys; t=email.utils.parsedate_to_datetime(sys.argv[1]); print(t.strftime('%a %b ') + ('%2d' % t.day) + t.strftime(' %H:%M:%S %Y'))" "$LM")
check "IMS RFC 850 304"        304 "$(code -H "If-Modified-Since: $LM850" $B/files/hello.txt)"
check "IMS asctime 304"        304 "$(code -H "If-Modified-Since: $LMASC" $B/files/hello.txt)"
check "IMS earlier 200"        200 "$(code -H 'If-Modified-Since: Sunday, 06-Nov-94 08:49:37 GMT' $B/files/hello.txt)"
check "IMS invalid ignored"    200 "$(code -H 'If-Modified-Since: Sun, 31 Feb 2100 00:00:00 GMT' $B/files/hello.txt)"
check "ETag + bad range 416"   416 "$(code -H "If-None-Match: $ET" -r 999- $B/files/hello.txt)"
GZ304=$(curl -s -D - -o /dev/null -H 'Accept-Encoding: gzip' $B/gz/page.html | tr -d '\r')
GZET=$(echo "$GZ304" | awk -F': ' 'tolower($1)=="etag"{print $2}')
GZ304=$(curl -s -D - -o /dev/null -H 'Accept-Encoding: gzip' -H "If-None-Match: $GZET" $B/gz/page.html | tr -d '\r')
check "gzip 304 same ETag+Vary" "304 $GZET Accept-Encoding" "$(echo "$GZ304" | head -1 | cut -d' ' -f2) $(echo "$GZ304" | awk -F': ' 'tolower($1)=="etag"{print $2}') $(echo "$GZ304" | awk -F': ' 'tolower($1)=="vary"{print $2}')"
check "return If-None-Match *"  "304 412 200" "$(code -H 'If-None-Match: *' $B/health) $(code -H 'If-Match: "x"' $B/health) $(code -H 'If-None-Match: "x"' $B/health)"
FUT=$(curl -s -D - -o /dev/null $B/q/future.txt | tr -d '\r')
check "future mtime: LM <= Date" ok "$(python3 -c "import email.utils,sys; lm,d=[email.utils.parsedate_to_datetime(x) for x in sys.argv[1:3]]; print('ok' if lm<=d else 'late')" "$(echo "$FUT" | awk -F': ' 'tolower($1)=="last-modified"{print $2}')" "$(echo "$FUT" | awk -F': ' 'tolower($1)=="date"{print $2}')")"
# the 205's head is followed directly by the next answer's status line: no byte of a body between
check "205 no body, CL 0, next answer right after the head" "205 0 HTTP/1.1 200" "$(printf 'GET /reset HTTP/1.1\r\nHost: localhost\r\n\r\nGET /health HTTP/1.1\r\nHost: localhost\r\nConnection: close\r\n\r\n' | nc -w 3 127.0.0.1 $PORT | python3 -c "import sys; h,_,r=sys.stdin.buffer.read().partition(b'\r\n\r\n'); ls=h.split(b'\r\n'); print(ls[0].split(b' ')[1].decode(), ' '.join(l.split(b':',1)[1].strip().decode() for l in ls if l.lower().startswith(b'content-length:')), r[:12].decode('latin-1'))")"
check "HEAD + Range 206 (as GET)" 206 "$(curl -s -I -o /dev/null -w '%{http_code}' -r 0-3 $B/files/hello.txt)"
check "long request line 414"  414 "$(python3 -c "print('GET /' + 'a'*40000 + ' HTTP/1.1\r\nHost: a\r\n\r\n', end='')" | nc -w 2 127.0.0.1 $PORT | head -1 | cut -d' ' -f2)"
check "https absolute-form"    "hello from leannginx" "$(curl -s --cacert "$TMP/ec.crt" --request-target "https://localhost:$TLSPORT/files/hello.txt" $T/files/hello.txt)"
check "https target on http 421" 421 "$(code --request-target "https://localhost/files/hello.txt" $B/files/hello.txt)"
check "SNI/Host mismatch 421"  421 "$(code --cacert "$TMP/ec.crt" -H 'Host: rsa.test' $T/files/hello.txt)"
# without SNI the port's default server (the first, localhost) gives its certificate and answers
check "no SNI: default server's certificate and answer" "localhost|hello from leannginx|421" "$(echo | openssl s_client -connect 127.0.0.1:$TLSPORT -noservername 2>/dev/null | openssl x509 -noout -subject 2>/dev/null | sed 's/.*CN *= *//')|$(printf 'GET /files/hello.txt HTTP/1.1\r\nHost: localhost\r\nConnection: close\r\n\r\n' | openssl s_client -connect 127.0.0.1:$TLSPORT -noservername -quiet 2>/dev/null | tail -1)|$(printf 'GET / HTTP/1.1\r\nHost: rsa.test\r\nConnection: close\r\n\r\n' | openssl s_client -connect 127.0.0.1:$TLSPORT -noservername -quiet 2>/dev/null | head -1 | cut -d' ' -f2)"
check "SNI/Host match 200"     "200 200" "$(code --cacert "$TMP/ec.crt" -H 'Host: LOCALHOST' $T/files/hello.txt) $(code --cacert "$TMP/rsa.crt" --resolve rsa.test:$TLSPORT:127.0.0.1 https://rsa.test:$TLSPORT/)"
# regex captures $1 … $9 (R68): return, try_files, proxy_pass; PCRE's priorities
check "captures: return"          "[42][ab][]" "$(curl -s $B/capr/ab/42)"
check "captures: try_files"       "hello from leannginx" "$(curl -s $B/capt/hello.txt)"
check "captures: try_files miss"  404 "$(code $B/capt/nothere.txt)"
check "captures: proxy_pass"      "from upstream" "$(curl -s $B/capp/u.txt)"
check "captures: proxy_pass confined" 400 "$(code --path-as-is "$B/capp/..;/x")"
check "captures: PCRE order in a redirect" "/x/a-bcd--" "$(curl -s -D - -o /dev/null "$B/capl/abcd" | tr -d '\r' | awk -F': ' 'tolower($1)=="location"{sub(/^http:\/\/[^\/]*/, "", $2); print $2}')"
check "captures: a decoded CR is percent-encoded in Location (one CR per head line)" "/x/a-c-%0DX:1- 1" "$(curl -s -D - -o /dev/null "$B/capl/ac%0DX:1" | awk -F': ' '{n+=gsub(/\r/,"")} tolower($1)=="location"{sub(/^http:\/\/[^\/]*/, "", $2); l=$2} END{print l, (n==NR)}')"
check "-t: captures accepted in a regex location" 0 "$(rejconf 'location ~ ^/a/(.*)$ { return 200 "$1"; }')"
check "-t: captures refused where unsupported" "1 1 1 1 1 1" "$(rejconf 'location ~ ^/a/(.*)$ { alias /srv/; }') $(rejconf 'return 200 "${1}";') $(rejconf 'location /a/ { proxy_pass http://127.0.0.1:1/x/$1; }') $(rejconf 'location ~ ^/a/(.*)$ { proxy_set_header X-A $1; proxy_pass http://127.0.0.1:1; }') $(rejconf 'location ~ ^/a/(b)++$ { return 200 "$1"; }') $(rejconf 'location ~ ^/(a)/ { proxy_pass http://h$1/x; }')"
kill $SRV 2>/dev/null; wait $SRV 2>/dev/null
# keepalive_timeout 0: every response says Connection: close (a second server on the same port)
printf 'http { keepalive_timeout 0; access_log off; server { listen 127.0.0.1:%s; return 200 "ka\\n"; } }\n' $PORT > "$TMP/ka0.conf"
"$BIN" -c "$TMP/ka0.conf" 2>/dev/null & SRV=$!
i=0; until curl -s -o /dev/null "$B/"; do i=$((i+1)); [ $i -gt 100 ] && break; sleep 0.05; done
check "keepalive_timeout 0"    "close" "$(curl -s -D - -o /dev/null $B/ | tr -d '\r' | awk -F': ' 'tolower($1)=="connection"{print $2}')"

# allow/deny over IPv6 (::1), when this host has it; skipped otherwise
kill $SRV 2>/dev/null; wait $SRV 2>/dev/null
printf 'http { access_log off; server { listen [::1]:%s; listen 127.0.0.1:%s; root %s/acl; location /open/ { allow ::1; deny all; } location /no/ { deny ::1/128; } location /mixed/ { allow 127.0.0.1; deny all; } } }\n' $PORT $PORT "$TMP" > "$TMP/v6.conf"
"$BIN" -c "$TMP/v6.conf" 2>/dev/null & SRV=$!
i=0; until curl -s -o /dev/null "$B/"; do i=$((i+1)); [ $i -gt 100 ] && break; sleep 0.05; done
if curl -g -s -o /dev/null "http://[::1]:$PORT/"; then
  V6="http://[::1]:$PORT"
  check "IPv6 allow ::1"     "200 403" "$(code -g $V6/open/a.txt) $(code $B/open/a.txt)"
  check "IPv6 deny ::1/128"  "403 200" "$(code -g $V6/no/a.txt) $(code $B/no/a.txt)"
  check "IPv4 rule, IPv6 peer" "403 200" "$(code -g $V6/mixed/a.txt) $(code $B/mixed/a.txt)"
else
  echo "skip IPv6 checks (no ::1 here)"
fi

# R24: a server is reached only through the address it listens on; R33: no scheme-relative Location
check "-t: \$server_name redirect needs a name" 1 "$(rejconf 'return 301 https://$server_name$request_uri;')"
check "-t: listen host name refused" 1 "$(printf 'http{server{listen admin.internal:%d;}}\n' "$PORT" > "$TMP/rej.conf"; "$BIN" -t -c "$TMP/rej.conf" >/dev/null 2>&1; echo $?)"
if python3 -c "import socket; socket.socket().bind(('127.0.0.2', 0))" 2>/dev/null; then
kill $SRV 2>/dev/null; wait $SRV 2>/dev/null
printf 'http { access_log off; server { listen 127.0.0.1:%s; server_name pub; location / { return 200 "pub\\n"; } location /evil.com/ { return 302 $request_uri; } } server { listen 127.0.0.2:%s; server_name admin.internal; return 200 "admin\\n"; } }\n' $PORT $PORT > "$TMP/la.conf"
"$BIN" -c "$TMP/la.conf" 2>/dev/null & SRV=$!
i=0; until curl -s -o /dev/null "$B/"; do i=$((i+1)); [ $i -gt 100 ] && break; sleep 0.05; done
check "listen address: other vhost unreachable" "pub" "$(curl -s -H 'Host: admin.internal' $B/)"
check "listen address: own vhost" "admin" "$(curl -s -H 'Host: pub' http://127.0.0.2:$PORT/)"
# R76: the certificate comes from the servers of the connection's local address, whatever the SNI
kill $SRV 2>/dev/null; wait $SRV 2>/dev/null
printf 'http { access_log off; server { listen 127.0.0.1:%s ssl; server_name localhost; ssl_certificate %s; ssl_certificate_key %s; return 200 "lo\n"; } server { listen 127.0.0.2:%s ssl; server_name rsa.test; ssl_certificate %s; ssl_certificate_key %s; return 200 "two\n"; } }\n' $TLSPORT "$TMP/ec.crt" "$TMP/ec.key" $TLSPORT "$TMP/rsa.crt" "$TMP/rsa.key" > "$TMP/lacert.conf"
"$BIN" -c "$TMP/lacert.conf" 2>/dev/null & SRV=$!
i=0; until echo | openssl s_client -connect 127.0.0.2:$TLSPORT -noservername >/dev/null 2>&1; do i=$((i+1)); [ $i -gt 100 ] && break; sleep 0.05; done
certcn() { echo | openssl s_client -connect "$1:$TLSPORT" $2 2>/dev/null | openssl x509 -noout -subject 2>/dev/null | sed 's/.*CN *= *//'; }
check "cert by address: other address, loopback SNI" "rsa.test" "$(certcn 127.0.0.2 '-servername localhost')"
check "cert by address: other address, no SNI" "rsa.test" "$(certcn 127.0.0.2 -noservername)"
check "cert by address: loopback, other SNI" "localhost" "$(certcn 127.0.0.1 '-servername rsa.test')"
check "cert by address: loopback name on other address" "two" "$(curl -sk --resolve localhost:$TLSPORT:127.0.0.2 https://localhost:$TLSPORT/)"
else
  echo "skip listen-address checks (127.0.0.2 is not a local address here)"
fi

# re-review fixes: unknown variables, absolute index, userinfo and mixed ssl refused at -t;
# $arg_/$http_/$cookie_, a variable after a written host, server_name "", empty absolute path,
# HEAD with Range, If-Range dates, alias continued by the URI
check "-t: unknown variables refused" "1 1 1 1 1" "$(rejconf 'return 200 "cap=$0";') $(rejconf 'return 200 "[$foo]";') $(rejconf 'location /a/ { alias /srv/$host/; }') $(rejconf 'error_page 404 /e/$uri;') $(rejconf 'add_header X-U $uri;')"
check "-t: absolute index only last" "1 0" "$(rejconf 'index /index.html a.html;') $(rejconf 'index a.html /index.html;')"
check "-t: redirect userinfo/host refused" "1 1 1 1 0" "$(rejconf 'return 302 https://example.com@evil.com/;') $(rejconf 'return 302 https://$args/;') $(rejconf 'return 302 http://:80/;') $(rejconf 'return 302 https://example.com$args;') $(rejconf 'return 301 https://$host$request_uri;')"
check "-t: mixed ssl on one port refused" 1 "$(printf 'http{server{listen 127.0.0.1:%d ssl; ssl_certificate %s; ssl_certificate_key %s;} server{listen 127.0.0.1:%d;}}\n' "$PORT" "$TMP/ec.crt" "$TMP/ec.key" "$PORT" > "$TMP/rej.conf"; "$BIN" -t -c "$TMP/rej.conf" >/dev/null 2>&1; echo $?)"
kill $SRV 2>/dev/null; wait $SRV 2>/dev/null
mkdir -p "$TMP/rr/img" "$TMP/rr/imgx" "$TMP/rr/h"
echo "in img" > "$TMP/rr/img/a.txt"; echo "in imgx" > "$TMP/rr/imgx/a.txt"; echo "in imga" > "$TMP/rr/imga"
echo "0123456789" > "$TMP/rr/h/f.txt"; touch -t 202001010000 "$TMP/rr/h/f.txt"
cat > "$TMP/rr.conf" <<EOF
http { access_log off;
  server { listen 127.0.0.1:$PORT; server_name named.example;
    location = / { return 200 "root:\$args\n"; }
    location /r1 { return 302 https://example.com\$request_uri; }
    location /vars { return 200 "[\$arg_a][\$http_x_t][\$cookie_c]\n"; }
    location /img { alias $TMP/rr/img; }
    location /al/ { alias $TMP/rr/img; }
    location /h/ { root $TMP/rr; }
    location /evil.com/ { return 302 \$request_uri; }
    location /enc/ { return 302 \$uri; }
  }
  server { listen 127.0.0.1:$PORT; server_name ""; return 200 "noname\n"; }
}
EOF
"$BIN" -c "$TMP/rr.conf" 2>/dev/null & SRV=$!
i=0; until curl -s -o /dev/null "$B/"; do i=$((i+1)); [ $i -gt 100 ] && break; sleep 0.05; done
check "written host, then \$request_uri" "https://example.com/r1?@evil.com/x" "$(curl -s -D - -o /dev/null "$B/r1?@evil.com/x" | tr -d '\r' | awk -F': ' 'tolower($1)=="location"{print $2}')"
check "redirect to \$uri names the same path (space, ?, %25, # encoded)" "/enc/my%20file /enc/a%3Fb /enc/a%2541 /enc/a%23b" "$(for u in my%20file a%3Fb a%2541 a%23b; do curl -s -D - -o /dev/null "$B/enc/$u" | tr -d '\r' | awk -F': ' 'tolower($1)=="location"{printf "%s ", $2}'; done | sed 's/ $//')"
check "//evil.com redirect stays here" "/evil.com/" "$(curl -s --path-as-is -D - -o /dev/null "$B//evil.com/" | tr -d '\r' | awk -F': ' 'tolower($1)=="location"{print $2}')"
check "\$arg_ \$http_ \$cookie_" "[1][v][w]" "$(curl -s -H 'X-T: v' -b 'c=w' "$B/vars?a=1")"
check "no Host: server_name \"\"" "noname 302" "$(curl -s -0 -H 'Host:' $B/ | tr -d '\n') $(code $B/r1)"
check "absolute form, empty path" "root:q" "$(curl -s --request-target 'http://named.example?q' $B/)"
check "HEAD with Range: 206, part length" "206 4" "$(curl -s -I -r 0-3 $B/h/f.txt | tr -d '\r' | awk 'NR==1{c=$2} tolower($1)=="content-length:"{l=$2} END{print c, l}')"
LM=$(curl -s -I $B/h/f.txt | tr -d '\r' | awk -F': ' 'tolower($1)=="last-modified"{print $2}')
check "If-Range: old Last-Modified date" 206 "$(code -r 0-3 -H "If-Range: $LM" $B/h/f.txt)"
touch -t 203001010000 "$TMP/rr/h/f.txt"
LM=$(curl -s -I $B/h/f.txt | tr -d '\r' | awk -F': ' 'tolower($1)=="last-modified"{print $2}')
check "If-Range: date in the current second is weak" 200 "$(code -r 0-3 -H "If-Range: $LM" $B/h/f.txt)"
check "alias without a trailing /: only its own folder (nginx would serve imgx/ and imga beside it)" "in img|404|404|404" "$(curl -s $B/img/a.txt)|$(code $B/imgx/a.txt)|$(code $B/img.x/a.txt)|$(code $B/al/a)"
check "-t warns about an alias without a trailing /" "2" "$("$BIN" -t -c "$TMP/rr.conf" 2>&1 | grep -c 'has no trailing')"

# include: every file a pattern with several '*' names is read; an include with a block, or with a
# pattern leannginx would not expand as glob(3) does, is refused (nothing in it silently dropped)
kill $SRV 2>/dev/null; wait $SRV 2>/dev/null
mkdir -p "$TMP/inc/auth" "$TMP/inc/acl" "$TMP/inc/locs" "$TMP/inc/site/adm" "$TMP/inc/site/acl" "$TMP/inc/site/vault"
for d in adm acl vault; do echo "$d secret" > "$TMP/inc/site/$d/s.txt"; done
printf 'auth_basic "inc";\nauth_basic_user_file %s;\n' "$TMP/users" > "$TMP/inc/auth/basic-auth.conf"
printf 'deny all;\n' > "$TMP/inc/acl/deny-all.conf"
printf 'location /vault/ { auth_basic "v"; auth_basic_user_file %s; }\n' "$TMP/users" > "$TMP/inc/locs/a.vault.conf"
printf 'location /vault/ { }\n' > "$TMP/inc/locs/.hidden.vault.conf"
: > "$TMP/inc/empty.conf"
printf 'http { access_log off; server { listen 127.0.0.1:%s; root %s/inc/site; location /adm/ { include %s/inc/auth/*-*.conf; } location /acl/ { include %s/inc/acl/*-*.conf; } include %s/inc/locs/*.*.conf; } }\n' $PORT "$TMP" "$TMP" "$TMP" "$TMP" > "$TMP/inc.conf"
"$BIN" -c "$TMP/inc.conf" 2>/dev/null & SRV=$!
i=0; until curl -s -o /dev/null "$B/"; do i=$((i+1)); [ $i -gt 100 ] && break; sleep 0.05; done
check "include *-*.conf keeps auth_basic" "401 200" "$(code $B/adm/s.txt) $(code -u smoke:hunter2 $B/adm/s.txt)"
check "include *-*.conf keeps deny all" 403 "$(code $B/acl/s.txt)"
check "include *.*.conf keeps a protected location (and skips a dot file)" 401 "$(code $B/vault/s.txt)"
check "-t: include with a block refused (auth_basic, deny all)" "1 1" "$(rejconf "location /x/ { include $TMP/inc/empty.conf { auth_basic \"a\"; auth_basic_user_file $TMP/users; } }") $(rejconf "location /x/ { include $TMP/inc/empty.conf { deny all; } }")"
check "-t: include patterns not expanded as glob(3) refused" "1 1 1 0" "$(rejconf "include $TMP/inc/a?th/*.conf;") $(rejconf "include $TMP/inc/[a]uth/*.conf;") $(rejconf "include $TMP/inc/*/basic-auth.conf;") $(rejconf "include $TMP/inc/empty.conf;")"

# limit_req / limit_conn, absolute index, $host:$server_port, refusals (R55-R59)
kill $SRV 2>/dev/null; wait $SRV 2>/dev/null
mkdir -p "$TMP/lim/lim" "$TMP/lim/limb" "$TMP/lim/cl"
for d in lim limb cl; do echo "$d" > "$TMP/lim/$d/a.txt"; done
echo "abs index" > "$TMP/lim/home.html"; echo "secret" > "$TMP/lim/secret.html"
cat > "$TMP/lim.conf" <<EOF
worker_processes 1;
http { access_log off;
  limit_req_zone \$binary_remote_addr zone=one:1m rate=1r/m;
  limit_req_zone \$binary_remote_addr zone=b2:1m rate=1r/m;
  limit_req_zone \$binary_remote_addr zone=r1s:1m rate=1r/s;
  limit_conn_zone \$binary_remote_addr zone=c1:1m;
  server { listen 127.0.0.1:$PORT;
    location /lim/ { limit_req zone=one; root $TMP/lim; }
    location /limb/ { limit_req zone=b2 burst=2 nodelay; limit_req_status 429; root $TMP/lim; }
    location /cl/ { limit_req zone=r1s burst=5; limit_conn c1 1; root $TMP/lim; }
    location /d/ { root $TMP/lim; index /home.html; }
    location /d2/ { root $TMP/lim; index /secret.html; }
    location /d3/ { root $TMP/lim; index none.html /home.html; }
    location = /home.html { root $TMP/lim; }
    location = /secret.html { deny all; root $TMP/lim; }
    location /retabs/ { return 301 http://\$host:\$server_port\$uri\$is_args\$args; }
  }
}
EOF
"$BIN" -c "$TMP/lim.conf" 2>/dev/null & SRV=$!
i=0; until curl -s -o /dev/null "$B/d/"; do i=$((i+1)); [ $i -gt 100 ] && break; sleep 0.05; done
check "limit_req: second request refused (503)" "200 503" "$(code $B/lim/a.txt) $(code $B/lim/a.txt)"
check "limit_req burst=2 nodelay, limit_req_status 429" "200 200 200 429" "$(code $B/limb/a.txt) $(code $B/limb/a.txt) $(code $B/limb/a.txt) $(code $B/limb/a.txt)"
code $B/cl/a.txt > "$TMP/cl1"; ( code $B/cl/a.txt > "$TMP/cl2" ) & CL=$!; sleep 0.3
check "limit_conn 1: a request while one is held is refused" "200 503" "$(cat "$TMP/cl1") $(code $B/cl/a.txt)"
wait $CL
check "limit_req delay: the held request is answered" 200 "$(cat "$TMP/cl2")"
check "absolute index: internal redirect with the query" "abs index" "$(curl -s "$B/d/?q=1")"
check "absolute index: the target location's deny applies" 403 "$(code $B/d2/)"
check "absolute index after a missing name: 404 when the directory does not exist (nginx)" "404 abs index" "$(code $B/d3/nodir/) $(mkdir -p "$TMP/lim/d3/sub"; curl -s $B/d3/sub/)"
check "redirect to \$host:\$server_port" "http://127.0.0.1:$PORT/retabs/x?a=1" "$(curl -s -D - -o /dev/null "$B/retabs/x?a=1" | tr -d '\r' | awk -F': ' 'tolower($1)=="location"{print $2}')"
limconf() { printf 'worker_processes 1;http{%s server{listen 127.0.0.1:%d;%s}}\n' "$1" "$PORT" "$2" > "$TMP/rej.conf"; "$BIN" -t -c "$TMP/rej.conf" >/dev/null 2>&1; echo $?; }
check "-t: limit zones with one worker; undeclared zone, other key, limit 0 refused" "0 1 1 1" "$(limconf 'limit_req_zone $binary_remote_addr zone=z:1m rate=1r/s; limit_conn_zone $binary_remote_addr zone=c:1m;' 'location / { limit_req zone=z burst=5 nodelay; limit_conn c 2; }') $(limconf '' 'limit_req zone=nope;') $(limconf 'limit_req_zone $remote_addr zone=z:1m rate=1r/s;' '') $(limconf 'limit_conn_zone $binary_remote_addr zone=c:1m;' 'limit_conn c 0;')"
check "-t: return 401, limit_req_status 401, add_header Upgrade/Keep-Alive refused" "1 1 1 1" "$(rejconf 'return 401;') $(rejconf 'limit_req_status 401;') $(rejconf 'add_header Upgrade h2c;') $(rejconf 'add_header Keep-Alive timeout=5;')"
check "-t: regex server name, nested location, error_page =code refused" "1 1 1" "$(rejconf 'server_name ~^www;') $(rejconf 'location /a { location /a/b { } }') $(rejconf 'error_page 404 =200 /x;')"
kill $SRV 2>/dev/null; wait $SRV 2>/dev/null

[ $fail = 0 ] && echo "all smoke checks passed" || { echo "some smoke checks FAILED"; exit 1; }
