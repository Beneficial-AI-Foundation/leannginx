# leannginx

A web server that reads **nginx configuration files**, written in Lean 4 and compiled to native
code through C. You can run it locally to serve a directory of pages, over HTTP or HTTPS. Its
request handling is specified by theorems that `lake build` checks: header parsing, path
normalisation, location matching (including regex locations), and the mapping from URLs to files.

It is built on two other verified Lean libraries:

- [LeanTLS](https://github.com/Beneficial-AI-Foundation/leantls) for HTTPS (TLS 1.3 as RFC 9846
  specifies it, with automatic KeyUpdate; its server side was written for leannginx),
- [lean-zip](https://github.com/kim-em/lean-zip) for gzip (a DEFLATE implementation whose
  `decompress (compress x) = x` is a theorem).

The headline guarantee (`route_confined` in [`LeanNginx/Spec.lean`](LeanNginx/Spec.lean)):

> For **every** configuration, **every** request and **every** state of the file system, every
> path the server `stat`s, serves or lists is the matched location's `root`/`alias` directory
> followed by *safe* segments (never empty, `.`, `..`, never containing `/` or NUL).

That excludes path traversal, including nginx's well-known `alias` off-by-slash bug
(`location /img { alias /data/img/; }` + `GET /img../secret`).

## The contract

[`LeanNginx/Requirements.lean`](LeanNginx/Requirements.lean) is the part to read: 73
requirements (R1–R64 and R67–R75; R40 is four theorems R40a–R40d and R42 four theorems R42a–R42d, 79 in
all)
in a few pages. Each is a plain sentence with its source (RFC section, nginx
documentation, CWE), followed by the exact Lean statement, written out in full and proved by
the specification (the `LeanNginx/Spec*.lean` files). The file also lists, just as explicitly,
what is **outside** the contract (the IO shell, the file-system model, features that are refused
rather than implemented).

| | Requirement |
|---|---|
| R1–R2 | A request is accepted only if well-formed and unambiguously framed (no duplicate `Host`/`Authorization`, exactly one `Host` in HTTP/1.1); nothing a client sends can start a new line |
| R3 | A path is decoded exactly once, into safe segments; `$uri` is stable and same-origin; normalisation is faithful |
| R4–R6 | The location is chosen by nginx's documented algorithm as we transcribed it: `selectLocation` equals `nginxSelect` (exact `=` ends the search; longest prefix remembered, used at once if `^~`; else the first matching regex in text order; else the remembered prefix) for every configuration and URI; that `nginxSelect` is faithful to nginx is checked by reading and by testing against nginx, not by Lean, and nginx on a case-insensitive file system matches without regard to case; exact wins; the regex matcher is exact, and the PCRE translation is proved for anchors (PCRE's `$`), alternation, literals, `~*`, classes; every regex has at most 10,000 nodes, and the matcher only ever holds one of an explicit finite list of states per pattern, so its work per byte is bounded by a constant of the pattern |
| R7–R13 | No path traversal; files outside the tree cannot change the answer; `root`, `alias`, `autoindex`, `try_files` and internal redirects do what the nginx docs say, except the deviations listed in [Not done yet](#not-done-yet) |
| R14–R16 | A file is served only by the location *chosen for the URI*, and only if that location's `auth_basic` passed; no content without access. nginx lets a regex location win over a plain prefix (`location /vault/ { auth_basic … }` + `location ~ \.png$ { }` serves `/vault/x.png` without a password, in nginx too): `nginx -t` warns about every such pair, and without a warning a regex location answering under a plain prefix refuses whatever that prefix refuses. Credentials are accepted exactly by nginx's rule for `$5$` hashes (the user file's first line for the user wins, the file read line by line in order; glibc's rounds bounds; any other hash format lets nobody in), SHA-256-crypt pinned by kernel-checked computation to Drepper's `rounds=1000` vector (a vector, not a proof of equality with glibc's `crypt`), a bounded buffer |
| R17 | The upstream gets the routed path (with a URI part: under that part, R53), and no CR/LF/space can reach its request line |
| R18–R23 | No response splitting; every response the server builds says where it ends (1xx/204/304 without a body, 416 with `Content-Length: 0`; a proxied upstream body that is chunked or ends at close goes out without a length and ends when the connection closes), routing errors are 4xx/5xx; ranges inside the file, 206 with the right `Content-Range`; 304 rules; gzip lossless and refused for `gzip;q=0`; listings inert |
| R24–R26 | A connection reaches only the servers of the address it was accepted on (`listen 127.0.0.1:…` is not reachable from another address, whatever the `Host`); among them the server block is chosen in nginx's order and the choice is determined (first exact name, then the first of the longest wildcards, then `default_server`, then the first server); `$server_name` from the configuration and `$request_uri` always origin-form; small RFC MUSTs |
| R27–R28 | The configuration means what its text says (`auth_basic` from the nearest block, servers and locations in text order, no duplicate locations, quoted strings decoded as nginx does); `nginx -t` accepts only what is implemented or a listed no-op, and refuses `satisfy`, `limit_except`, `if`, … instead of ignoring them |
| R29 | `auth_basic` and confinement hold for the whole answer, across index files, `try_files` and `error_page` (at most 10 hops) |
| R30 | Request framing follows RFC 9112: the head ends at its first empty line, the body length comes from one unambiguous `Content-Length` or `chunked`, so a front proxy that follows the same rules frames requests the same way (heads with bare-LF line ends are accepted, as the RFC allows, and a stricter front proxy may read those differently); keep-alive decided in one place and announced truthfully |
| R31 | Proxy heads are unambiguous both ways: one `Host`, one `Content-Length`, no hop-by-hop fields, no 1xx taken as the final answer, chunked bodies decoded exactly, counted bodies relayed exactly |
| R32 | Error answers keep `Allow`/`WWW-Authenticate` through `error_page`; access and error log lines cannot be forged |
| R33 | Every `Location` the server builds keeps only printable bytes (no space, no control byte; `\` and `@` are printable). It is one of three shapes: a path with exactly one leading `/` (so `GET //evil.com/` with `return 302 $request_uri` answers `/evil.com/`), an absolute URL whose host the configured text wrote, or a relative path. Every `Location` of an in-memory answer has one of those shapes or is the operator's own `error_page` URL or `add_header` entry. `nginx -t` refuses `$server_name` in a redirect of a nameless server |
| R34 | Chunked request bodies: only on HTTP/1.1 with `chunked` alone and no `Content-Length`; a strict decoder that is sound and complete for the RFC 9112 grammar with limits (chunk sizes of 1–16 hex digits, extensions up to 4096 bytes, trailers up to 32 KiB; a valid 17-digit size is refused; bare LF refused, extensions and trailers parsed and dropped), so the end of the body is unambiguous; the body limit holds throughout; the proxy forwards the decoded body with `Content-Length`; an HTTP/1.0 upstream answer with `Transfer-Encoding` is 502 |
| R35 | Proxy manners: no forwarding loops (`nginx -t` refuses a `proxy_pass` to the server itself; a request whose `Via` names this server gets 508), `Via` appended upstream, `Max-Forwards` for `OPTIONS`, `TRACE` never proxied, 1xx relayed to HTTP/1.1 clients only |
| R36 | `proxy_set_header`: an empty value removes the field, any other value replaces the client's exactly once; the upstream head stays unambiguous |
| R37 | Preconditions (`If-Match`, `If-Unmodified-Since`, `If-None-Match`, `If-Modified-Since`, `If-Range`) are evaluated exactly in RFC 9110 §13.2.2's order; HTTP dates read in all three formats; a 304 carries the `ETag`, `Last-Modified` and `Vary` its 200 would; `return` texts and listings have no validators |
| R38 | 421 when the TLS certificate's server is not the one the `Host` selects, or for an `https://` target without TLS (`-t` refuses `ssl` and plain `listen`s on one address and port, so a plain server is never behind another's certificate); `Last-Modified` never in the future; 205 without content; `Range` only for GET and HEAD (a HEAD gets GET's head); 414 for a too-long request line (431 for too-long fields); `https://` absolute-form targets accepted |
| R39 | `allow`/`deny`: the first matching rule decides (no match: allowed), the nearest level's list replaces inherited ones; a refused client gets 403 before `auth_basic`, and no content of that location through index, `try_files` or `error_page`; CIDR matching is "same first `len` bits"; the client is `clientOf` of the TCP peer (R42d) |
| R40a–R40d | RFC 9110/9112 MUSTs of the pure layer: only origin-form and `http://`/`https://` absolute-form targets with a host; heads over 32 KiB refused (414 or 431); field values trimmed; empty list elements ignored; upstream heads with whitespace before a colon or obs-fold refused (502); generated heads well-formed (`HTTP/1.1`, no whitespace before colons, HEAD = GET head without `Range`, no `Content-Length` on 304, no duplicate fields in file answers, `Basic realm` a valid quoted-string); the head the proxy sends upstream says `HTTP/1.0`, starts with `Host`, has one `Connection: close`, `Content-Length` and no `Transfer-Encoding`, an origin-form target, and every other client field unchanged and in order unless `proxy_set_header` names it; responses relay the upstream's other fields unchanged and in order (its `Date`, `Server`, `X-Accel-Redirect`, framing and hop-by-hop fields are dropped; `add_header` lines are appended on 2xx/3xx) |
| R41 | A request line that cannot be used (not `method SP target SP version`, such as HTTP/0.9's `GET /path`; a bad method, version or target) is refused as soon as the line is complete, with the status the whole head would get whatever followed; no accepted request is refused early. A file location answers 405 to a standard method other than GET and HEAD and 501 to an unknown one (`get` is unknown: methods are case-sensitive) |
| R42a–R42d | The connection loop's decisions are proved step functions (`connStep`, `chunkNext`): the requests answered on a connection are, in order, consecutive pieces of the byte stream, each ending where its own framing says, so a body is never read as a request; conflicting framing is 400 and closes. Head, body and upstream-head sizes and the deadline values are bounded. An upstream body is relayed by `RelaySt.feed` (exactly `n` bytes, or decoded by the strict chunked decoder), and the client connection is kept only when the response was completely framed. The client address (`clientOf`), the request's variables (`requestVars`), the user files (`usersFor`) and the TLS certificate (`pickIdentityBy`, among the servers of the local address) reach the proofs through named functions. Trusted: that the shell's loops do the I/O the steps say, and that the sweeper enforces the deadlines |
| R43 | The whole connection (`Shell.serveConn`, the code the server runs) over a model of the world in which reads arrive in any pieces, time out, close or fail, writes fail, `stat` answers change between questions and the clock says anything: each exchange reads exactly one request and answers it as `answerRequest` decides, with `Date`, `Server` and the right `Connection` field on every final head; 1xx only to HTTP/1.1; the connection goes on only after a `keep-alive` head; it ends with exactly one close and nothing after; on an `ssl` port everything goes through the TLS link. Trusted: that the IO effects (`ioOps`, the links) do what the model's do |
| R44 | A file range is written exactly as its bytes are in the file (a prefix of them if a write fails) |
| R45 | The proxy, run over the model: one connection attempt, one request (`proxyHead` of `proxyPlan`, then the body) written once and first, the upstream connection closed last; the client gets interim heads, then a 502/504 page or one `clientFields` head followed by exactly `RelaySt.run` of the bytes read |
| R46 | `root`, `alias`, `auth_basic_user_file` and the location heads in the configuration the server runs (after the `-p` prefix) are what the text says; the deployed hackme.click configuration elaborates to exactly its locations, realms, user files, roots and alias |
| R47 | Every date written is an RFC 9110 IMF-fixdate (grammar written out from the RFC); a `Range` of another unit is ignored; proxied answers are not evaluated against preconditions |
| R48 | The proxy speaks HTTP/1.1 upstream; a body of unknown length is re-chunked for HTTP/1.1 clients and the last chunk is sent only when the upstream body ended, so a cut-short body is visibly incomplete |
| R49 | All three HTTP-date formats are read (RFC 850 years 1970–2069); entity-tag lists split only at commas outside tags |
| R50 | Ranges as RFC 9110 §14 and nginx read them: unit in any case, spaces allowed, invalid sets 416, several ranges as `multipart/byteranges` with CRLF-only delimiters, a boundary that occurs in no part, `Content-Range` per part and none in the head |
| R51 | Where nginx is as correct, the same answer: fragments dropped, nginx's reason phrases and pages (302 "Moved Temporarily", 401 page title, no page for 418), 412/416 pages, `return` text typed by the URI's extension, `ETag` on `error_page` files |
| R52 | Named locations are refused by `-t` |
| R53 | `proxy_pass` with a URI part: the upstream path starts with the URI part and has no `.`/`..` segment, as sent or decoded (off-by-slash `GET /public../admin` is 400) |
| R54 | `nginx -t` warns about every accepted directive without effect, including the unenforced limits and TLS knobs; only process-model and buffer knobs are silent |
| R55 | `limit_req` (leaky bucket, `$binary_remote_addr`, `rate` in r/s or r/m, `burst`, `nodelay`/`delay`, `limit_req_status`): over every sequence of limiter calls, a client gets at most `rate · window + burst + 1` requests through in any window; nginx's level and delay arithmetic |
| R56 | `limit_conn` (`limit_conn_status`): the count a zone keeps for a client is exactly its requests in progress, never above the configured number |
| R57 | Limits are decided before `allow`/`deny` and `auth_basic`, once per request (the shell asks the limiter at most twice); every zone keeps a fixed number of lists of at most 8 entries, sized by `limit_*_zone`'s size |
| R58 | `index /abs.html` (last name only) is an internal redirect with the query, so the target location's `allow`/`deny`, `auth_basic` and confinement apply |
| R59 | Nested locations, regex server names and `error_page … =code` are refused by `-t` in every configuration (proved, not only tested) |
| R60 | A password check costs the same SHA-256 compressions, entries visited and compared bytes for every user name and every password up to 64 bytes (then by length only); the hash comparison has no early exit |
| R61 | Fields the server does not act on change nothing (non-interference): `Upgrade`, a request's `Content-Range`, `If-Range` on answers without range support |
| R62 | The proxy forwards conditional fields and frames an upstream status by its class |
| R63 | `100 Continue` is sent as soon as the head is complete, before any content is read |
| R64 | On an `ssl` port every HTTP byte goes to the TLS link as application data, then exactly one `close_notify` |
| R67 | The shell's limiter I/O (proved over the model of its effects): it asks the limiter with the clock `max now last`, waits the delay it is told, and gives every place back, also on an exception |
| R68 | Regex captures `$1`…`$9` in `return`, `try_files` and `proxy_pass`: a thread machine without backtracking finds a match exactly when the location's regex does, its captures are PCRE's first match (leftmost start, backtracking order: alternation left first, greedy longest, lazy shortest, unset groups empty), it holds at most a constant of the pattern of threads, and a capture is a piece of the routed path (so R7, R17, R33, R53 cover it) |
| R69 | A full `limit_req` list evicts its least recently written state into the list's debt instead of refusing a new client; every other client's window bound (R55) still holds |
| R70 | Every field line of every response head and every upstream request head is an RFC 9110/9112 `field-line` (grammar written from the ABNF), for every name and value, and the server's own parser reads it back |
| R71 | A file changed in the current second gets a weak `ETag`; a 206 carries the 200's `Vary`; CONNECT, OPTIONS and TRACE ignore conditional fields; routing, limits and access read no field but `Authorization`; `add_header` cannot add connection-specific fields |
| R72 | Every 401 the server answers carries `WWW-Authenticate: Basic realm=…`, over all internal redirects and `error_page`s: `auth_basic` (which sends the challenge) is the only source of the server's own 401s; `-t` refuses `return 401` and `limit_*_status 401`, `try_files =401` answers 500 |
| R73 | Over LeanTLS's model (the interpreter the server runs), the wire of an `ssl` connection is records whose application data is exactly the HTTP bytes it sent, also across LeanTLS's automatic KeyUpdate (RFC 9846 §5.5), the only other records being KeyUpdates, ending with `close_notify`; the TLS link's send and close are exactly LeanTLS's `Conn.write` and `Conn.close`, the socket shut down only after it |
| R74 | Every request target sent upstream is at most 8192 bytes, the longest the server reads itself (RFC 9110 §2.3); a longer one after strict re-encoding is 414 |
| R75 | The upstream `Host` is the configured upstream's or a valid authority: a `proxy_set_header Host` value that is not one falls back to the configured host (RFC 9112 §3.2) |

Writing the contract down found five real bugs, fixed with their specs on 29 November 2026: a
CR/LF injection into proxied request lines through a `try_files` fallback query, regex anchors
applied to the whole alternation (`^/private|\.bak` missed `/x/file.bak`), `$server_name`
taken from the client's `Host`, `return 204 "x"` sending a body (and a 416 without
`Content-Length`) on keep-alive connections, and the first instead of the longest wildcard
`server_name` winning.

A second review (30 November 2026) restated every function of the pure layer against nginx's
behaviour and moved the remaining decisions out of `Main.lean` (R27–R33). It found and fixed:

- quoted strings in `nginx.conf` dropped the backslash of unknown escapes, so
  `location ~ "^/admin/\d+"` became `^/admin/d+` and its `auth_basic` never applied (fail-open);
- a second `location /a` was accepted and shadowed the first one's `auth_basic`;
- `$request_uri` kept the absolute form (`GET http://evil.com/x`), an open redirect through
  `return 301 https://$server_name$request_uri`;
- `Accept-Encoding: gzip;q=0` was ignored;
- regex `$` matched only at the very end, while nginx (PCRE) also matches before a final newline:
  `GET /admin%0A` skipped `location ~ ^/admin$` and its `auth_basic` (fail-open against nginx);
- POSIX classes (`[[:digit:]]`) were misparsed as a set plus a literal `]`;
- `try_files … =code` could take its status from the request (`=$args`); it is now a literal
  400–599;
- `error_page` answers lost the error's `Allow` and `WWW-Authenticate` headers;
- chunked upstream bodies were relayed raw, and 1xx upstream answers were relayed unfiltered;
- a 502 was appended after an upstream response head had already been sent;
- there was no upstream connect timeout;
- `add_header` was missing on proxied responses;
- the redirection-cycle error message wrote decoded CR/LF into the error log;
- a user listed twice in the user file was not checked against its first line, as nginx does;
- `keepalive_timeout 0` still sent `Connection: keep-alive`.

A third review (11 December 2026) checked the requirements against mutants of the code and against
nginx-tests, and moved the connection loop and what the shell takes from outside into the pure
layer (R42a–R42d). It found and fixed:

- R4 only said that the chosen location was a valid one: a `selectLocation` that never chose a
  plain prefix location (dropping every `location /admin/ { auth_basic … }`) satisfied it. R4 is
  now equality with our step-by-step transcription of nginx's documented algorithm.
- a regex location without `auth_basic` took URIs from a plain prefix location with it
  (`/vault/x.png`), silently, as in nginx; `nginx -t` now warns.
- `GET //evil.com/` with `return 302 $request_uri;` sent `Location: //evil.com/`, which is
  scheme-relative and leaves the site. `https://$server_name$request_uri` in a server without a
  name gave `https:////evil.com/x`. The `Location` is now built by `redirectLocation`. That
  function drops control bytes, collapses leading `/` and `\` into one `/`, and keeps a scheme
  only when the configured text starts with one. `nginx -t` refuses `$server_name` in a
  redirect of a server that has no name. R33 proves the result for every request and
  configuration, end to end through `answerRequest`.
- `listen` addresses were parsed but ignored, so `listen 127.0.0.1:8080; server_name
  admin.internal;` answered any client that sent `Host: admin.internal`. Each connection now
  sees only the servers of its local address (`Config.atLocal`, nginx's per-address server
  lists), and TLS certificate selection follows the same rule. `nginx -t` refuses a `listen`
  with a host name: only IP addresses, `*` and `localhost` are accepted. R24 proves the result.
- chunked upstream bodies were decoded by a lenient decoder of their own; they now go through the
  strict decoder of request bodies (R34, R42c), and a short, malformed, chunked or
  close-delimited relay closes the client connection.
- the regex matcher's work over a whole URI was argued, not proved; it is now proved to hold one
  of an explicit finite list of states per pattern (R6).

> ⚠ **Research code.** It is meant for local development and demos, not as an internet-facing
> replacement for nginx. See [Not done yet](#not-done-yet).

## Quick start

```sh
# needs elan (https://github.com/leanprover/elan); Lean 4.36.0 is pinned and installed on first build
git clone https://github.com/Beneficial-AI-Foundation/leannginx && cd leannginx
lake update --keep-toolchain && scripts/patch-deps.sh   # fetch dependencies; patch lean-zip for 4.36
lake build                 # checks every proof and spec, no binary (first time ≈5 min: lean-zip's proofs)
lake build lnginx          # builds the server: .lake/build/bin/lnginx
.lake/build/bin/lnginx     # serves ./html on http://127.0.0.1:8080/ using ./conf/nginx.conf
```

Then open <http://127.0.0.1:8080/>. Stop it with Ctrl-C. Requests are logged to
`logs/access.log` in nginx's `combined` format.

### HTTPS

```sh
scripts/gen-cert.sh        # self-signed ECDSA certificate for localhost in conf/
# uncomment the HTTPS server at the end of conf/nginx.conf, restart, open https://localhost:8443/
```

Browsers warn about a self-signed certificate. With [mkcert](https://github.com/FiloSottile/mkcert)
you get one your browser trusts:
`mkcert -ecdsa -cert-file conf/localhost.crt -key-file conf/localhost.key localhost 127.0.0.1`.
RSA certificates work too.

### Serve your own site

```sh
lnginx -t                          # test the configuration, like nginx -t
lnginx -p /path/to/prefix          # prefix: relative root/alias/access_log paths start here
lnginx -c /path/to/site.conf       # use another configuration file
lnginx -V                          # version and what is verified
```

A configuration:

```nginx
http {
    include mime.types;              # relative to the configuration file's directory
    gzip on;
    gzip_types text/css application/javascript application/json;

    server {
        listen 127.0.0.1:8000;
        listen 127.0.0.1:8443 ssl;
        ssl_certificate     localhost.crt;
        ssl_certificate_key localhost.key;

        root /Users/me/www;
        location / { try_files $uri $uri/ /index.html; }           # single-page app
        location /api/ { proxy_pass http://127.0.0.1:3000/; }
        location ~* \.(png|jpe?g|gif|svg)$ { add_header Cache-Control "max-age=86400"; }
    }
}
```

To install it, copy the binary somewhere on your `PATH`, for example
`cp .lake/build/bin/lnginx ~/.local/bin/`. It has no runtime dependencies.

## What works

| Area | Supported |
|---|---|
| Syntax | nginx block syntax, `#` comments, quoted strings, `include` (with `*` globs), `nginx -t`-style errors (`unknown directive`, `invalid number of arguments`, …) |
| Main / events | `worker_processes` (Linux: SO_REUSEPORT workers), `events { worker_connections N; }` (open client connections per process, default 512; more are closed at once); `pid` and other tuning directives accepted; `user` refused by `-t` (leannginx does not drop privileges) |
| `http` | `server`, `types`, `include`, `default_type`, `access_log` (path or `off`), `keepalive_timeout`, `server_tokens`, `client_max_body_size`, plus everything inheritable below |
| `server` | `listen` (`port`, `addr:port` with an IPv4/IPv6 address, `*` or `localhost`, `[v6]:port`, `default_server`, `ssl`; the address restricts which connections reach the server; a single process cannot bind `127.0.0.1:p` and `*:p` together (EADDRINUSE), that works only with `worker_processes` > 1 on Linux), `server_name` (exact, `*.example.com`, `.example.com`), `location`, `return` |
| `location` | `=` exact, `^~`, prefix, `~` and `~*` regex; nginx's order (exact, longest prefix, first matching regex unless the prefix is `^~`). `root`, `alias`, `index`, `autoindex`, `try_files` (incl. `=404`, `$uri/`, fallback URI), `return code [text\|URL]` (incl. `444`), `proxy_pass http://…`, `proxy_set_header`, `add_header`, `error_page` |
| Access | `allow`/`deny` (`address`, `CIDR`, IPv4 and IPv6, `unix:`, `all`) in `http`, `server`, `location`: first match wins, 403 (with `error_page 403`) before `auth_basic` (nginx's default `satisfy all`); an IPv4-mapped IPv6 peer is checked as IPv4 when the list has IPv4 rules, as nginx does; a network with host bits set is masked with a warning. The address is the TCP peer: behind a load balancer it is the balancer's (`set_real_ip_from`/`real_ip_header` are refused) |
| HTTPS | `listen … ssl`, `ssl_certificate`, `ssl_certificate_key` (ECDSA P-256 or RSA, PEM), SNI picks the server's certificate, TLS 1.3 with ChaCha20-Poly1305 and X25519/P-256, `$scheme`, nginx's 400 for plain HTTP on a TLS port. `ssl_protocols`, `ssl_ciphers`, `ssl_session_*` are accepted and ignored |
| gzip | `gzip`, `gzip_types` (`text/html` always, `*` for all), `gzip_min_length`, `gzip_comp_level`, `gzip_vary`; weak ETags for compressed responses, never for ranges |
| Regex | literals, `.`, `[…]`, `[^…]`, POSIX classes `[[:digit:]]`, `\d \w \s \D \W \S`, groups, `(?:…)`, `\|`, `* + ? {n} {n,} {n,m}` and their lazy forms, `^`, `$` (also before a final newline, as in PCRE); `~*` folds ASCII case; captures `$1`…`$9` (PCRE's first match, R68); unsupported escapes are refused |
| Variables | `$uri`, `$document_uri`, `$request_uri`, `$args`, `$query_string`, `$is_args`, `$host`, `$server_name`, `$request_method`, `$remote_addr`, `$server_port`, `$scheme`, `$arg_NAME`, `$http_NAME`, `$cookie_NAME`, also as `${name}`, in `return` and `try_files` (and the `proxy_set_header` variables); any other variable, and any variable in other directives, is refused by `-t` (`lookup_isSome_iff`, `argsError_expanding`, `argsError_literal`) |
| HTTP | HTTP/1.0 and 1.1, keep-alive, pipelining, `Expect: 100-continue`, `HEAD`, absolute-form targets, `405` for other standard methods on static files and `501` for unknown ones; a request line that cannot be used (HTTP/0.9's `GET /path` included) is refused as soon as it is complete |
| Static files | MIME types, `Last-Modified` (never later than `Date`), nginx-format `ETag`, preconditions in RFC 9110 order (`If-Match`, `If-Unmodified-Since`, `If-None-Match`, `If-Modified-Since`, `If-Range`; dates in all three HTTP-date formats; `412`, `304` with the 200's `ETag` and `Vary`), single byte ranges for GET and HEAD (`206`/`416`; `If-Range` with a date only when `Last-Modified` is at least a second old, a strong validator), streaming of large files |
| Errors | nginx's built-in error pages; `error_page` internal redirects (keeping the status code); at most 10 internal redirects |
| Proxy | `proxy_pass http://host[:port][/uri]` with DNS, nginx's URI replacement rule, hop-by-hop header removal, `502`/`504`; `proxy_set_header` (inherited as in nginx; an empty value removes the field; `$proxy_host`, `$proxy_port`, `$proxy_add_x_forwarded_for`, `$http_<name>` and the variables above; framing, connection, `Via` and `Max-Forwards` fields are refused); `Via` on upstream requests with loop detection (508), `Max-Forwards` for `OPTIONS`, `TRACE` refused (405), 1xx relayed to HTTP/1.1 clients |

Directives that only tune nginx internals (`sendfile`, `tcp_nopush`, hash sizes, …) are accepted
silently. So are the timeout and limit knobs `client_header_timeout`, `client_body_timeout`,
`send_timeout`, `proxy_connect_timeout`, `proxy_read_timeout`, `proxy_send_timeout` and
`keepalive_requests`: their values are ignored, and the built-in limits apply (60 s each for the
request head, the request body, a stalled write, and connecting to and reading from the upstream;
no limit on requests per connection). Ones whose absence changes responses (`expires`,
`charset`, `log_format`, `gzip_proxied`, `absolute_redirect`, …) are accepted with a warning.
`lnginx -t` refuses (R28): every directive it does not know or that is not allowed where it is
written; access-control and header-rewriting directives that are not implemented (`satisfy`,
`limit_except`, `if`, `rewrite`, `set_real_ip_from`, `proxy_hide_header`, `ssl_verify_client`,
…); `user`; duplicate locations; `client_max_body_size` outside `http`; a variable it does not
implement in `return` or `try_files` (`$0`, `${1}` and named captures included), any variable in a
directive whose arguments are used as written (`alias`, `root`, `index`, `error_page`,
`add_header`, …), and in `proxy_pass` anything but regex captures in a regex location; an absolute `index` file (`index /index.html`, an internal
redirect in nginx); a `listen … ssl` and a plain `listen` on the same address and port; a
redirect whose host is not `$host`, `$server_name` or written out (an empty host, a host starting
with `:`, `@` in it, or a variable other than `$request_uri`/`$uri` right after it); a
`proxy_pass` back to the server itself; and `$server_name` in a redirect of a server without a
name.

## How it is built

```
LeanNginx/Bytes.lean     byte strings, `b!"…"` literals
LeanNginx/Uri.lean       percent-decoding, path normalisation  ─┐
LeanNginx/Http.lean      request-head parser (RFC 9112)         │
LeanNginx/Regex.lean     regex parser, derivative matcher       │ pure, specified
LeanNginx/Config.lean    nginx.conf lexer, parser, elaborator   │
LeanNginx/Route.lean     server/location selection, routing     │
LeanNginx/Response.lean  headers, error pages, ranges, gzip     │
LeanNginx/Auth.lean      Basic auth, the user file               │
LeanNginx/Crypt.lean     SHA-256-crypt                           │
LeanNginx/Serve.lean     connection loop steps, internal         │
                         redirects, error_page, framing          │
LeanNginx/Proxy.lean     upstream heads, relaying, chunked       │
LeanNginx/ProxyManners.lean  Via, Max-Forwards, proxy_set_header ─┘
LeanNginx/Proofs/        supporting lemmas (CryptVector/: generated by scripts/gen_crypt_vector.py)
LeanNginx/Requirements.lean  the contract: 47 requirements, read this first
LeanNginx/Spec*.lean     the specification (the test suite): Spec, SpecConfig, SpecCore,
                         SpecServe, SpecAuthRegex, SpecAccess, SpecProxy2, SpecRfc,
                         SpecChunked, SpecCond, SpecReqLine, SpecConn, SpecVhost, SpecRouting
LeanNginx/Audit.lean     generated axiom audit of every requirement and spec
Main.lean                IO shell: sockets, TLS, files, clock, logs (not specified)
```

Routing needs to know which files exist, but the router is pure: `route` returns a small
program (`Step`) that asks `stat` questions. `Main.lean` answers them with real `stat` calls;
the specs quantify over *all* possible answers, so they hold whatever is on disk.

Networking uses Lean's built-in `Std.Async` (libuv). The only hand-written C in leannginx is
`c/reuseport.c` (~130 lines with comments: two functions, an SO_REUSEPORT bind and a socket-abort
for the send timeout, until `Std.Async` offers them, each with its contract written above it); LeanTLS has none. lean-zip brings five C files (577 lines: four in
lean-zip, `io_ffi.c` in its `zipCommon` package) that the gzip path runs. Each primitive has a
pure-Lean reference, and lean-zip's proofs are about those references; lean-zip itself calls the C
trusted (and conformance-tested) to refine them, so it is part of what you trust here.

The Lean version is 4.36.0, LeanTLS's. lean-zip's pinned commit (2f7a63f) declares 4.35 and three
of its proofs need small changes on 4.36 (Lean 4.36's `simp` folds `1 <<< k` literals);
`patches/lean-zip-2f7a63f-lean-v4.36.patch` holds them and `scripts/patch-deps.sh` applies it to
`.lake/packages/lean-zip` (run it after `lake update` or a fresh clone; it does nothing when the
patch is already applied). When lean-zip has a 4.36 commit, pin it and drop both. LeanTLS brings
Mathlib as a dependency of its proof-only library; leannginx never imports it, so it is fetched
but not built.

## What's proved

In `LeanNginx/Spec.lean` and the twenty-nine other `LeanNginx/Spec*.lean` files: 1163 theorems, restated
as the 73 requirements (79 theorems) of [`LeanNginx/Requirements.lean`](LeanNginx/Requirements.lean);
all 1242 are pinned by the axiom audit. Of the 183 RFC 9110/9112 MUSTs that apply to leannginx,
177 are proved, 2 are implemented but not proved, and 4 are not implemented ([docs/rfc-coverage.md](docs/rfc-coverage.md)).
They use only `propext`, `Classical.choice` and `Quot.sound` (no `sorry`, no `native_decide`),
except `gzip_roundtrip`, which is lean-zip's theorem and also trusts the compiled checker that
`bv_decide` uses. Below is the original overview; the requirements file has the full list, and
[`docs/function-audit.md`](docs/function-audit.md) maps every function to the theorems about it.
[`docs/coverage.md`](docs/coverage.md) shows how much of nginx's directive reference and of RFC
9110/9112 is implemented and proved, and what "proved" does and does not mean.

**For all inputs:**

- *Request parsing:* accepted methods are tokens; header names are tokens and values contain no
  NUL/CR/LF (`parseRequest_values_no_crlf`); `Transfer-Encoding` is accepted only as `chunked`
  alone on HTTP/1.1 without `Content-Length` (`parseRequest_chunked`), every `Content-Length`
  agrees with the length used (`parseRequest_no_transfer_encoding`,
  `parseRequest_content_length`), and the chunked decoder accepts exactly the grammar
  (`chunkFeed_sound`, `chunkFeed_complete`, `chunked_unique`), which rules out CL/TE request
  smuggling; the host contains no
  `/`, CR, LF, quotes or `<`.
- *Paths:* every segment of a normalised path is safe (`normalizePath_segments_safe`);
  percent-decoding inverts percent-encoding; encoded output has no CR/LF/space/quotes/`<>`.
  A request path is decoded exactly once (`normalizePath_decodes_once`), and reading its `$uri`
  back gives the same path (`normalizePath_uri_stable`).
- *Regex:* the matcher accepts a URI exactly when the URI is in the regex's language
  (`regexMatches_iff`, against the textbook inductive definition). It works by derivatives, so it
  never backtracks, and `mkAlt` keeps derivatives in a normal form, so the matcher's state after
  any input is one of an explicit finite list computed from the pattern (`regex_finite_states`,
  Brzozowski's theorem for this normal form): the work per byte is bounded by a constant of the
  pattern, whatever the URI. The constant can be exponential in the pattern's size.
- *Locations:* `selectLocation` is nginx's documented search, `nginxSelect`, written step by step
  from the nginx `location` documentation in `SpecRouting.lean` (`selectLocation_eq_nginxSelect`,
  equality for every list of locations and URI). That transcription is ours; that it matches nginx
  is checked by reading and by testing against nginx, not by Lean. So the selected location matches, an exact match
  always wins, a selected prefix is the longest, a selected regex is the first matching one, a
  `^~` longest prefix beats every regex, and some location is chosen whenever one matches
  (`selectLocation_total`).
- *Servers:* a connection reaches only the servers of the local address it was accepted on
  (`selectServer_local`, `Config.atLocal`); among them the choice is nginx's order, determined,
  not only valid (`selectServer_exact_first`, `selectServer_wildcard_first`). The selected server
  listens on the request's port.
- *Confinement:* `route_confined` / `route_serves_under` (above).
- *`try_files` and internal redirects:* `try_files $uri $uri/ …` in a `root` location can only
  serve `root` + the request's own `$uri`, the URI its location (and `auth_basic`) was selected on
  (`tryFiles_uri_serves_request_file`), so a double-encoded path (`/%2561dmin/…`) cannot be routed
  by one location and served from another's files. Internal redirects (index files, the
  `try_files` fallback) carry a normalised path that is not decoded again, and confinement holds
  after them (`route_internal_safe`, `route_confined_after_redirect`).
- *Authorization:* whenever routing behind `auth_basic` serves a file, it is the file of a path
  that selects the *same* location as the request, and that location's access check passed
  (`routeAuth_file_authorized`). A `try_files` entry built from client input
  (`try_files /q/$args.html` with `GET /?../admin/page`) therefore cannot serve a protected
  location's file: a hit that belongs to another location becomes an internal redirect — resolved
  *without* `stat`ing that location's file, so its existence cannot leak — and that location's
  rules then decide (nginx serves it outright, past `/admin/`'s `auth_basic`). Proved:
  `routeAuth_file_authorized` (the file served is authorized) and `tryFiles_crossLoc_noLeak`
  (the cross-location case is non-interfering).
  The check that applies is the chosen location's. A regex location that can match a URI under a
  plain prefix location with `auth_basic` or `deny` makes `nginx -t` warn unless it refuses at
  least the same requests (same user file, same `allow`/`deny` list); without a warning, every URI
  under such a prefix is answered by a location written for that path or by a regex location that
  refuses whatever the prefix refuses (`regexShadows_sound`, `elabConfig_no_shadow`). Write
  `location ^~ /vault/` to keep regexes out entirely, as hackme.click does.
- *Request framing:* the head ends at the first empty line of the buffer, the body starts right
  after it and inside the buffer (`findHeadEnd_first`).
- *Connection loop:* `Main.connLoop` does I/O around `connStep`, which makes every decision (that
  the loop does only that is checked by reading the code, not proved). The
  requests it answers on one connection are, in order, consecutive pieces of the byte stream,
  each ending where its own framing says (`pipeline_sound`, `connStep_serve_wire`,
  `connStep_chunked_wire`), so no body is ever read as a request; conflicting framing is 400 and
  closes (`parseRequest_conflict_400`, `connStep_refuse_closes`). A proxied body is relayed by
  `RelaySt.feed`, and the client connection is kept only when the response said where its body
  ends and the body sent ends there (`relay_keep_framed`).
- *Hosts and credentials:* the host a request is routed by contains host characters only
  (`hostName_chars`); a Basic-auth user name never contains `:` (`basicCreds_user_no_colon`);
  HTTP/1.0 without keep-alive and `Connection: close` end the connection (`keepAlive_cases`);
  preconditions are evaluated exactly as RFC 9110 §13.2.2 orders them (`fileAnswer_rfc`, R37),
  and every HTTP date the server writes reads back as its instant (`parseHttpDate_httpDate`);
  on HTTPS, a `Host` that selects another server than the TLS name is 421 (R38).
- *Redirects:* every `Location` is built by `redirectLocation`: only printable bytes, a path with
  exactly one leading `/`, an absolute URL with a non-empty host and no userinfo, or a relative
  path (`redirectLocation_shape`, `answerRequest_locations`, `redirectTarget_authority`, R33). A
  host written in the configuration is the `Location`'s host for every request: a variable after
  it cannot continue it (`return 302 https://example.com$args` with `?@evil.com/x` gives
  `https://example.com/@evil.com/x`, `redirectTarget_written_host`), and `-t` refuses such texts
  anyway (`redirectTarget_accepted_host`).
- *Reverse proxy:* for a `proxy_pass` without a URI part, the upstream gets the path that was
  routed, decoded once and re-encoded with only unreserved bytes, `/` and `%XX`, never a segment
  some servers read as `..` (`..;`, `\`) (`route_proxy_target`, R17). nginx forwards the client's raw path, so `/admin/..%2Fapi/x` (routed as
  `/api/x`) can reach an upstream under `/admin/`.
- *Responses:* a rendered head has exactly one line per field plus the status line and the empty
  line, whatever the values (`renderHead_lines`); header names and values contain no CR/LF
  (`renderHead_values_safe`), autoindex text is HTML-escaped and every autoindex link is one
  segment with no `:` or `/`, so a file named `javascript:alert(1)` stays a file name
  (`autoindexHref_relative`), byte ranges lie inside the file
  and `Content-Length` equals the bytes sent (`fileResponse_body_in_file`).
- *gzip:* decompressing what the server's gzip encoder produces returns the file (`gzip_roundtrip`,
  with lean-zip's decoder and about the pure-Lean reference bodies of lean-zip's C primitives; the
  binary runs the C); compression is
  used only for clients that accept it, never for range requests and never for files above 1 MiB,
  which bounds the memory a request can make compression use (`gzipApplies_requires`).
- *Basic auth:* only a user from the user file with a matching password passes
  (`basicOk_sound`), and a 401 comes before any file is looked at (`routeAuth_denied`). A password
  longer than 511 bytes never matches and is not hashed (`verifyCrypt_long_password`), which
  bounds the buffer one request can make the hashing build (`cryptWork_bounded`). Every check
  makes exactly one SHA-256-crypt run (one setup) and hashes the user file's largest `rounds`
  (at least 1000) in all, padding a smaller entry's run with extra rounds, whether the user
  exists, has a usable hash or not (`authRun_rounds`, `basicOkTimed_runs`, through the
  `@[csimp]` `basicOk_eq_timed` behind the compiled check), so neither the runs nor the rounds
  reveal which users exist. Time itself is not modelled: a round's cost still depends on the
  salt's length (16 bytes for the padding salt and `openssl passwd -5` hashes), the final
  comparison is not constant time, one entry with a large `rounds` makes every check of that file
  that expensive, and there is no rate limit on attempts.
- *allow/deny:* the decision is the first matching rule of the nearest level's list, allowed when
  none matches (`accessDenied_iff`, `effective_access`); a refused client gets 403 before
  `auth_basic` and before any file is looked at (`routeAuth_access_denied`); content is only ever
  handed out by a location that lets the client in, across internal redirects
  (`serveRequest_content_access`), and a `try_files` entry into a refusing location is redirected
  without a `stat` (`route_tryFiles_denied`); `cidrMatch_iff_bits` proves nginx's mask comparison
  is "same first `len` bits" (R39).

**In LeanTLS** (`LeanTLS/Spec/Server.lean`, kernel-checked): the server accepts only TLS 1.3,
ChaCha20-Poly1305, a signature scheme the client offered and a well-formed key share it sent;
ECDSA signing reproduces the RFC 6979 vector; the client's and server's hello messages parse with
each other's parser; a loaded certificate and key always belong together.

**Concrete vectors** (kernel-checked): request heads (minimal GET, missing Host, CL+TE, duplicate
CL, `Host :`, obs-fold, NUL, HTTP/2.0, bad hosts, absolute-form), URI normalisation (`.`/`..`,
encoded traversal, `%00`, `%2F`), the full `location` example from nginx's documentation
(A–E, including the `~*` regex), regex syntax and its error cases, end-to-end routing on a test
server and file system (index, 301 for directories, autoindex, `return`, 404, 405, `alias`, the
alias traversal), double-encoded requests against an `auth_basic` location and a denying location
next to `try_files`, index files in directories named `a?b` and `100%`, byte ranges, `Accept-Encoding` and `gzip_types`, the RFC 9110 date example,
ETags, server names, variables, config lexing/parsing, `listen` and size/time arguments.

**Not covered by specs:** the IO effects in `Main.lean` and the TLS connection loop in
`LeanTLS/Server.lean`. The connection code itself (`Shell.lean`: the connection loop, reading
requests and bodies, answering, files, the proxy and the relay) is generic over its effects, and
R43–R45 prove what it does over a model of them. Still trusted, as the smallest named primitives:
that `Main`'s effects behave as the model's (`recv` returns the next bytes, a timeout, the
peer's close or an error; `send` writes the bytes or fails; `close` closes, on TLS after LeanTLS's
`close_notify` (the records a connection asks for are R64; what LeanTLS puts on the wire for them
is proved over LeanTLS's model, R73); `stat`/`statPath`, `openFile`/`read`, `readWhole`, `gzipFile` (lean-zip),
`listDir` answer from the file system; `monoMs`/`nowSecs` are clocks; `connect` resolves and
connects); socket I/O (`Std.Async`, libuv, `c/reuseport.c`: `lnginx_tcp_bind_reuseport` and
`lnginx_tcp_abort`, contracts in the file); the sweeper that enforces the deadlines; LeanTLS's
socket effects (that they deliver the bytes its model says, LeanTLS's own trusted base); lean-zip's C (577 lines); and the decisions
the shell still makes itself: the `-p` prefix string (`absolutize` itself is proved, R46), the exact-name check on
case-insensitive file systems (`statPath`, `exactNames`, `caselessDir`, a heuristic), the
listeners built per address and port (`uniq`, which merges `ssl`), loading the TLS identities and
their mapping to servers, the upstream's DNS lookup and address choice (IPv4 first), `listDir`,
the socket address reads (`getsockname`, `getpeername`), the worker processes, the small-file
cache and `include`/glob expansion. `scripts/smoke.sh` checks them end to end (277 checks, including hostile requests, a `try_files` auth bypass attempt, HTTPS with ECDSA and RSA certificates, SNI, a TLS 1.2
client being refused, gzip and regex locations).

The IO shell also has limits that the specs cannot state: the request head (and the TLS
handshake) must arrive within 60 s in all, however slowly its bytes come (nginx's
`client_header_timeout`), a write that makes no progress for 60 s fails and closes the
connection (nginx's `send_timeout`; `c/reuseport.c` shuts the socket down, since libuv cannot
cancel a write), at most `worker_connections` connections are open, and on a
case-insensitive file system (macOS, Windows, casefolded mounts) a file is found only if every
name below `root`/`alias` is spelled exactly as on disk. The specs model the file system as a
function of the path bytes; without that check `GET /ADMIN/x` would select `location /` and read
the file under `location /admin/`.

### Penetration tests (25 November 2026)

A local server with password-protected locations, `try_files` (including the
`/q/$args.html` pattern), `alias`, regex locations, autoindex, error pages, a secret file outside
the root and HTTPS was attacked from outside: about 120 path, auth, parsing and splitting probes,
and resource attacks (slow clients, connection floods, large bodies, gzip, ranges, 8 KB URIs,
500 malformed or mutated TLS handshakes).

Held: every attempt to leave the root (`..`, single and double encoding, overlong UTF-8,
backslashes, NUL), request smuggling (CL/CL, CL/TE, obs-fold, bare CR), header injection, the
regex matcher's cost, TLS parsing.

Found and fixed: `try_files /q/$args.html` served another location's file past its `auth_basic`
(now `routeAuth_file_authorized`); upper-case paths on macOS read files under a protected
location; slow clients kept connections open indefinitely (per-read timeouts only, and none at
all inside a TLS record); no limit on connections; 32 parallel requests for a 10 MB HTML file
with gzip took 1.8 GB of memory; autoindex linked a file named `javascript:…` as a script URL.

Second round (proxy, timing, slow readers, pipelining, TLS record floods, 5,000 mutated requests):
`proxy_pass` forwarded the raw path (`/admin/..%2Fapi/x`, `/api/..;/admin`); a wrong password
took 15.6 ms for a real user and 0.3 ms for an unknown one; a client that stopped reading held
its connection forever. Fixed: the raw path (`route_proxy_target`) and the send timeout; the
timing gap only in part then (a real user still made two hashing runs and an unknown one a single
run: 92.3 ms against 87.8 ms with a 511-byte password, found by the third review); every check
now makes one run (R16), and its work is padded to a fixed count (R60). Each attempt still costs
that CPU time; `limit_req` (R55) can now limit the attempts. A third review also found `proxy_pass` with
a URI part walkable out of its prefix (`GET /public../admin`), fixed by R53.
Pipelining (100,000 requests in one connection) costs the same per request; 200,000
ChangeCipherSpec records after a handshake and the mutated requests changed nothing.

```sh
./audit.sh            # regenerate LeanNginx/Audit.lean after changing specs
scripts/smoke.sh      # end-to-end check of the built binary
```

## Performance

Against nginx 1.31.9 on the same 14-core Apple-silicon laptop: same files and configuration,
access logs off, keep-alive, best of two alternating rounds (`hey`). Requests per second unless
noted.

| Scenario | leannginx | nginx, 1 worker | nginx, 14 workers |
|---|---:|---:|---:|
| `return 200` | 23,435 | 107,474 | 106,343 |
| 628 B file | 17,494 | 38,150 | 42,171 |
| 129 KB page | **9,674** | 5,219 | 11,387 |
| 129 KB page with gzip | **12,256** | 5,291 | 31,386 |
| gzip output for that page | **17,554 B** | 19,072 B | 19,072 B |
| HTTPS `return 200` | 7,836 | 88,366 | 73,589 |
| HTTPS, new connection per request | 1,398 | 6,699 | 7,504 |
| HTTP, one 200 MB file | 3.7 GB/s | 10.4 GB/s | 10.2 GB/s |
| HTTPS, one 50 MB file | 28.7 MB/s | 537 MB/s | 541 MB/s |

Where the time goes, and what was done about it:

- **One event loop.** Lean's `Std.Async` runs all socket I/O through one libuv loop, and its TCP
  sockets cannot share a port between processes (no `SO_REUSEPORT`), so nginx's one-process-per-core
  model is not available. Throughput is nearly flat from 1 to 14 threads. Each request therefore
  keeps its loop operations to a minimum: reads have no timer of their own (a once-a-second
  watchdog cancels overdue reads), small files go out in one write, and the `Date` header is
  formatted once a second.
- **Small-file cache.** Small files and their gzip encodings are kept in memory, keyed by path,
  size and mtime from the `stat` the router does anyway, so a changed file is never served stale.
- **Poly1305.** The MAC runs a 26-bit-limb implementation in LeanTLS that is about 50x faster than
  the arbitrary-precision specification and is proved equal to it for every key and message
  (`Poly1305.macFast_eq`, used through `@[csimp]`). HTTPS bulk transfer went from 5.7 to 28.7 MB/s.
  ChaCha20 and the handshake arithmetic (X25519, P-256) are the next candidates for the same
  treatment.

## Not done yet

- HTTPS: no HelloRetryRequest (clients that send neither an X25519 nor a P-256 key share fail),
  no AES-GCM, no session resumption, no HTTP/2. Bulk TLS throughput is low (see above).
- `alias` inside a regex location, named captures and captures in `proxy_set_header` (refused by
  `-t`); `proxy_pass` with captures appends the request's query and percent-encodes the captures
  (nginx does neither); named locations (`@name`, refused by `-t`, R52), nested locations, regex server names and
  `error_page … =code` (refused by `-t` in every configuration, R59), `rewrite`, `if`, `map`,
  `upstream` blocks, `expires`, custom `log_format`. An absolute `index` name must be the last
  of its directive (nginx only warns).
- `limit_req`/`limit_conn` (R55–R57): keyed on `$binary_remote_addr` only; zones need
  `worker_processes 1` (state lives in one process, no shared memory); no `limit_req_dry_run`,
  `limit_*_log_level` or `limit_rate`. A full `limit_req` list evicts its least recently
  written state (R69) as nginx evicts the least recently used one, but per list of 8 states
  rather than per zone, and the evicted bucket stays as the list's debt, which a new client in
  that list starts from until it leaks (nginx starts it empty); so R55's per-client bound holds
  however many addresses share a list. A full `limit_conn` list refuses, as in nginx. The
  shell's limiter I/O (clock, delay, giving places back) is proved over the model (R67).
- Limits leannginx does not take from the configuration (`keepalive_requests`,
  `client_header_timeout`, body, send and proxy timeouts) and the TLS knobs (`ssl_protocols`,
  `ssl_ciphers`, …) are accepted with a `-t` warning and have no effect (R54): its built-in 60 s
  deadlines and LeanTLS's fixed protocol version and cipher suites apply.
- gzip applies to static files up to 1 MiB; larger files, proxied responses and autoindex pages
  are sent uncompressed.
- `proxy_pass` without a URI sends the normalised, re-encoded path instead of the client's raw
  one (nginx), and paths with a `..;`/`.;` segment or a backslash get 400 there. With a URI part,
  a path whose join with the URI part makes a dot segment (`location /public` +
  `proxy_pass http://up/public/` + `GET /public../admin`) gets 400 where nginx forwards
  `/public/../admin` (R53).
- `try_files` deliberately differs from nginx when an entry's path belongs to another location:
  instead of serving that file under the current location, routing continues there (an internal
  redirect), so its access rules apply.
- On case-insensitive file systems nginx matches locations without regard to case; leannginx
  instead requires file names to match exactly, as on Linux.
- Not a security audit: the proofs cover the pure core; `Main.lean`, LeanTLS's connection loop,
  lean-zip's C, the Lean runtime and libuv are tested, not proved.
- Request bodies with `Transfer-Encoding: chunked` are decoded in full (up to
  `client_max_body_size`) before the request is handled or proxied; the upstream gets them
  with `Content-Length`. A coding before `chunked` (e.g. `gzip, chunked`) gets 501 as in nginx;
  `chunked` missing, not last or repeated, `Transfer-Encoding` on HTTP/1.0 or with
  `Content-Length` get 400 (RFC 9112 §6.3; nginx answers 501 for a lone unknown coding).
  Trailer fields are parsed and dropped.
- `proxy_set_header Host ""` keeps the upstream's own `Host` (nginx would send none); a second
  `proxy_set_header` for the same field in one block is refused (nginx sends both). `Via` is added
  to upstream requests only, not to responses (a gateway may omit it there; nginx sends none).
- `proxy_pass` speaks HTTP/1.1 to the upstream with `Connection: close` (one upstream
  connection per request, no upstream keep-alive), does not support `https://` upstreams or
  WebSockets (an upstream `101` is a 502). A body of unknown length is re-chunked for HTTP/1.1
  clients, with the last chunk only when the upstream body really ended (R48). An `error_page`
  that points at a proxied location is fetched with GET and without the request body.
- Several byte ranges are answered as `multipart/byteranges` (R50) when together they are no
  longer than the file (nginx's limit) and 1 MiB (else the whole file, which RFC 9110 allows);
  the boundary is nginx's counter, skipping a value that occurs in a part. An invalid range set
  is 416 as in nginx; a range on an empty file is 416 (nginx answers 200).
- `auth_basic` makes one SHA-256-crypt run for every user name, padded to a fixed work count
  (R16, R60); each attempt with a long password costs tens of milliseconds of CPU unless
  `limit_req` limits the attempts. The cost model counts operations; their time on the machine
  is not proved.
- Symlinks are followed, as in nginx's default (`disable_symlinks off`).
- `auth_basic` accepts SHA-256-crypt (`$5$`) hashes only, and passwords of up to 511 bytes (the
  limit of libxcrypt's `crypt`); longer ones get 401.

## License

MIT. `conf/mime.types` lists the common types from nginx's file of the same name.
