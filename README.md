# leannginx

A web server that reads **nginx configuration files**, written in Lean 4 and compiled to native
code through C. You can run it locally to serve a directory of pages, over HTTP or HTTPS. Its
request handling is specified by theorems that `lake build` checks: header parsing, path
normalisation, location matching (including regex locations), and the mapping from URLs to files.

It is built on two other verified Lean libraries:

- [LeanTLS](https://github.com/Beneficial-AI-Foundation/leantls) for HTTPS (TLS 1.3; its server
  side was written for leannginx),
- [lean-zip](https://github.com/kim-em/lean-zip) for gzip (a DEFLATE implementation whose
  `decompress (compress x) = x` is a theorem).

The headline guarantee (`route_confined` in [`LeanNginx/Spec.lean`](LeanNginx/Spec.lean)):

> For **every** configuration, **every** request and **every** state of the file system, every
> path the server `stat`s, serves or lists is the matched location's `root`/`alias` directory
> followed by *safe* segments (never empty, `.`, `..`, never containing `/` or NUL).

That excludes path traversal, including nginx's well-known `alias` off-by-slash bug
(`location /img { alias /data/img/; }` + `GET /img../secret`).

## The contract

[`LeanNginx/Requirements.lean`](LeanNginx/Requirements.lean) is the part to read: 26
requirements in a few pages. Each is a plain sentence with its source (RFC section, nginx
documentation, CWE), followed by the exact Lean statement, written out in full and proved by
the specification in `Spec.lean`. The file also lists, just as explicitly, what is **outside**
the contract (the IO shell, the file-system model, features that are refused rather than
implemented).

| | Requirement |
|---|---|
| R1–R2 | A request is accepted only if well-formed and unambiguously framed; nothing a client sends can start a new line |
| R3 | A path is decoded exactly once, into safe segments; `$uri` is stable and same-origin |
| R4–R6 | The location is chosen in nginx's order; exact wins; the regex matcher is exact |
| R7–R13 | No path traversal; files outside the tree cannot change the answer; `root`, `alias`, `autoindex`, `try_files` and internal redirects do what the nginx docs say |
| R14–R16 | A file is served only by the location whose `auth_basic` passed; no content without access; credentials checked with bounded work |
| R17 | The upstream gets the routed path, and no CR/LF/space can reach its request line |
| R18–R23 | No response splitting; every response says where it ends (1xx/204/304 without a body, 416 with `Content-Length: 0`); ranges inside the file; 304 rules; gzip lossless; listings inert |
| R24–R26 | Server blocks chosen as nginx does (exact, then longest wildcard); `$server_name` from the configuration; small RFC MUSTs |

Writing the contract down found five real bugs, fixed with their specs on 29 November 2026: a
CR/LF injection into proxied request lines through a `try_files` fallback query, regex anchors
applied to the whole alternation (`^/private|\.bak` missed `/x/file.bak`), `$server_name`
taken from the client's `Host`, `return 204 "x"` sending a body (and a 416 without
`Content-Length`) on keep-alive connections, and the first instead of the longest wildcard
`server_name` winning.

> ⚠ **Research code.** It is meant for local development and demos, not as an internet-facing
> replacement for nginx. See [Not done yet](#not-done-yet).

## Quick start

```sh
# needs elan (https://github.com/leanprover/elan); Lean 4.35.0 is pinned and installed on first build
git clone https://github.com/Beneficial-AI-Foundation/leannginx && cd leannginx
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
| Main / events | `worker_processes` (Linux: SO_REUSEPORT workers), `events { worker_connections N; }` (open client connections per process, default 512; more are closed at once); `user`, `pid`, … accepted |
| `http` | `server`, `types`, `include`, `default_type`, `access_log` (path or `off`), `keepalive_timeout`, `server_tokens`, `client_max_body_size`, plus everything inheritable below |
| `server` | `listen` (`port`, `addr:port`, `[v6]:port`, `default_server`, `ssl`), `server_name` (exact, `*.example.com`, `.example.com`), `location`, `return` |
| `location` | `=` exact, `^~`, prefix, `~` and `~*` regex; nginx's order (exact, longest prefix, first matching regex unless the prefix is `^~`). `root`, `alias`, `index`, `autoindex`, `try_files` (incl. `=404`, `$uri/`, fallback URI), `return code [text\|URL]` (incl. `444`), `proxy_pass http://…`, `add_header`, `error_page` |
| HTTPS | `listen … ssl`, `ssl_certificate`, `ssl_certificate_key` (ECDSA P-256 or RSA, PEM), SNI picks the server's certificate, TLS 1.3 with ChaCha20-Poly1305 and X25519/P-256, `$scheme`, nginx's 400 for plain HTTP on a TLS port. `ssl_protocols`, `ssl_ciphers`, `ssl_session_*` are accepted and ignored |
| gzip | `gzip`, `gzip_types` (`text/html` always, `*` for all), `gzip_min_length`, `gzip_comp_level`, `gzip_vary`; weak ETags for compressed responses, never for ranges |
| Regex | literals, `.`, `[…]`, `[^…]`, `\d \w \s \D \W \S`, groups, `(?:…)`, `\|`, `* + ? {n} {n,} {n,m}`, `^`, `$`; `~*` folds ASCII case |
| Variables | `$uri`, `$document_uri`, `$request_uri`, `$args`, `$query_string`, `$is_args`, `$host`, `$server_name`, `$request_method`, `$remote_addr`, `$server_port`, `$scheme`, also as `${name}` |
| HTTP | HTTP/1.0 and 1.1, keep-alive, pipelining, `Expect: 100-continue`, `HEAD`, absolute-form targets, `405` for non-GET on static files |
| Static files | MIME types, `Last-Modified`, nginx-format `ETag`, `If-None-Match`, `If-Modified-Since`, single byte ranges (`206`/`416`, `If-Range`), streaming of large files |
| Errors | nginx's built-in error pages; `error_page` internal redirects (keeping the status code); at most 10 internal redirects |
| Proxy | `proxy_pass http://host[:port][/uri]` with DNS, nginx's URI replacement rule, hop-by-hop header removal, `502`/`504` |

Directives that only tune nginx internals (`sendfile`, `tcp_nopush`, hash sizes, timeouts, …)
are accepted silently. Ones whose absence changes responses (`expires`, `charset`,
`proxy_set_header`, `log_format`, `gzip_proxied`, …) are accepted with a warning.

## How it is built

```
LeanNginx/Bytes.lean     byte strings, `b!"…"` literals
LeanNginx/Uri.lean       percent-decoding, path normalisation  ─┐
LeanNginx/Http.lean      request-head parser (RFC 9112)         │
LeanNginx/Regex.lean     regex parser, derivative matcher       │ pure, specified
LeanNginx/Config.lean    nginx.conf lexer, parser, elaborator   │
LeanNginx/Route.lean     server/location selection, routing     │
LeanNginx/Response.lean  headers, error pages, ranges, gzip    ─┘
LeanNginx/Proofs/        supporting lemmas
LeanNginx/Requirements.lean  the contract: 26 requirements, read this first
LeanNginx/Spec.lean      the specification (the test suite)
LeanNginx/Audit.lean     generated axiom audit of every requirement and spec
Main.lean                IO shell: sockets, TLS, files, clock, logs (not specified)
```

Routing needs to know which files exist, but the router is pure: `route` returns a small
program (`Step`) that asks `stat` questions. `Main.lean` answers them with real `stat` calls;
the specs quantify over *all* possible answers, so they hold whatever is on disk.

Networking uses Lean's built-in `Std.Async` (libuv). The only hand-written C in leannginx is
`c/reuseport.c` (~114 lines: an SO_REUSEPORT bind and a socket-abort for the send timeout, until
`Std.Async` offers them); LeanTLS has none. lean-zip ships four small C primitives (fast byte
copies), each with a pure-Lean reference and a proof that they agree.

The Lean version is 4.35.0 because that is what lean-zip's pinned commit builds with. When you
update dependencies, use `lake update --keep-toolchain`, or Lake will move to LeanTLS's newer
toolchain, which lean-zip does not build with yet.

## What's proved

In [`LeanNginx/Spec.lean`](LeanNginx/Spec.lean): 134 theorems, restated as the 26 requirements of
[`LeanNginx/Requirements.lean`](LeanNginx/Requirements.lean); all 160 are pinned by the axiom audit.
They use only `propext`, `Classical.choice` and `Quot.sound` (no `sorry`, no `native_decide`),
except `gzip_roundtrip`, which is lean-zip's theorem and also trusts the compiled checker that
`bv_decide` uses.

**For all inputs:**

- *Request parsing:* accepted methods are tokens; header names are tokens and values contain no
  NUL/CR/LF (`parseRequest_values_no_crlf`); `Transfer-Encoding` is never accepted, and every
  `Content-Length` agrees with the length used (`parseRequest_no_transfer_encoding`,
  `parseRequest_content_length`), which rules out CL/TE request smuggling; the host contains no
  `/`, CR, LF, quotes or `<`.
- *Paths:* every segment of a normalised path is safe (`normalizePath_segments_safe`);
  percent-decoding inverts percent-encoding; encoded output has no CR/LF/space/quotes/`<>`.
  A request path is decoded exactly once (`normalizePath_decodes_once`), and reading its `$uri`
  back gives the same path (`normalizePath_uri_stable`).
- *Regex:* the matcher accepts a URI exactly when the URI is in the regex's language
  (`regexMatches_iff`, against the textbook inductive definition). It works by derivatives, so it
  never backtracks.
- *Locations:* the selected location matches; an exact match always wins; a selected prefix
  location is the longest matching one; a selected regex location is the first matching one in
  configuration order; a plain prefix is selected only if no regex matches
  (`selectLocation_sound`, `_exact`, `_longest`, `_regex`, `_prefix_no_regex`). The selected
  server listens on the request's port.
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
- *Request framing:* the head ends at the first empty line of the buffer, the body starts right
  after it and inside the buffer (`findHeadEnd_first`).
- *Hosts and credentials:* the host a request is routed by contains host characters only
  (`hostName_chars`); a Basic-auth user name never contains `:` (`basicCreds_user_no_colon`);
  HTTP/1.0 without keep-alive and `Connection: close` end the connection (`keepAlive_cases`);
  a 304 is sent only for a matching ETag or an exact `If-Modified-Since` (`notModified_iff`).
- *Reverse proxy:* the upstream gets the path that was routed, decoded once and re-encoded with
  only unreserved bytes, `/` and `%XX`, never a segment some servers read as `..` (`..;`, `\`)
  (`route_proxy_target`). nginx forwards the client's raw path, so `/admin/..%2Fapi/x` (routed as
  `/api/x`) can reach an upstream under `/admin/`.
- *Responses:* a rendered head has exactly one line per field plus the status line and the empty
  line, whatever the values (`renderHead_lines`); header names and values contain no CR/LF
  (`renderHead_values_safe`), autoindex text is HTML-escaped and every autoindex link is one
  segment with no `:` or `/`, so a file named `javascript:alert(1)` stays a file name
  (`autoindexHref_relative`), byte ranges lie inside the file
  and `Content-Length` equals the bytes sent (`fileResponse_body_in_file`).
- *gzip:* decompressing what the server sends returns the file (`gzip_roundtrip`); compression is
  used only for clients that accept it, never for range requests and never for files above 1 MiB,
  which bounds the memory a request can make compression use (`gzipApplies_requires`).
- *Basic auth:* only a user from the user file with a matching password passes
  (`basicOk_sound`), and a 401 comes before any file is looked at (`routeAuth_denied`). A password
  longer than 511 bytes never matches and is not hashed (`verifyCrypt_long_password`), which
  bounds the work one request can ask for (`cryptWork_bounded`). An unknown user name costs the
  same hashing as a wrong password (`basicOk_eq_timed`, the `@[csimp]` behind the compiled check),
  so response times do not reveal which users exist.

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

**Not covered by specs:** `Main.lean` (sockets, file reads, logs, the proxy's byte relay) and the
TLS connection loop in `LeanTLS/Server.lean`. `scripts/smoke.sh` checks them end to end
(83 checks, including hostile requests, a `try_files` auth bypass attempt, HTTPS with ECDSA and RSA certificates, SNI, a TLS 1.2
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
its connection forever. All fixed (`route_proxy_target`, `basicOk_eq_timed`, the send timeout).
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
- Regex captures (`$1`), so `alias` inside a regex location is rejected; named locations
  (`@name`), nested locations, `rewrite`, `if`, `map`, `upstream` blocks, `expires`, custom
  `log_format`.
- gzip applies to static files up to 1 MiB; larger files, proxied responses and autoindex pages
  are sent uncompressed.
- `proxy_pass` without a URI sends the normalised, re-encoded path instead of the client's raw
  one (nginx), and paths with a `..;`/`.;` segment or a backslash get 400 there.
- `try_files` deliberately differs from nginx when an entry's path belongs to another location:
  instead of serving that file under the current location, routing continues there (an internal
  redirect), so its access rules apply.
- On case-insensitive file systems nginx matches locations without regard to case; leannginx
  instead requires file names to match exactly, as on Linux.
- Not a security audit: the proofs cover the pure core; `Main.lean`, LeanTLS's connection loop,
  the Lean runtime and libuv are tested, not proved.
- Request bodies with `Transfer-Encoding: chunked` get `411 Length Required`.
- `proxy_pass` speaks HTTP/1.0 to the upstream, does not support `https://` upstreams or
  WebSockets, and closes the client connection after a proxied response.
- Multipart byte ranges (several ranges in one request) are answered with the whole file, which
  RFC 9110 allows.
- `alias` deliberately differs from nginx in one case: with `location /img { alias /data/img; }`,
  `/imgx/a` maps to `/data/img/x/a` (always inside the alias directory), not `/data/imgx/a`.
- Symlinks are followed, as in nginx's default (`disable_symlinks off`).
- `auth_basic` accepts SHA-256-crypt (`$5$`) hashes only, and passwords of up to 511 bytes (the
  limit of libxcrypt's `crypt`); longer ones get 401.

## License

MIT. `conf/mime.types` lists the common types from nginx's file of the same name.
