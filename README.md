# leannginx

leannginx is a web server that reads **nginx configuration files**. It is written in Lean 4 and
compiled to native code through C. It serves static sites and acts as a reverse proxy, over HTTP
or HTTPS. The decisions about a request (is it well formed, where does it end, which `server` and
`location` handle it, which file answers it, who may see it) are made by pure Lean functions, and
`lake build` checks proofs about them for every possible input. HTTPS comes from
[LeanTLS](https://github.com/Beneficial-AI-Foundation/leantls) (TLS 1.3), gzip from
[lean-zip](https://github.com/kim-em/lean-zip).

> ⚠ **Research code.** It is meant for local development and demos, not as an internet-facing
> replacement for nginx. It has not been audited. See [Known problems](#known-problems).

## Quick start

```sh
# needs elan (https://github.com/leanprover/elan); Lean 4.36.0 is pinned and installed on first build
git clone https://github.com/Beneficial-AI-Foundation/leannginx && cd leannginx
lake update --keep-toolchain && scripts/patch-deps.sh   # fetch dependencies; patch lean-zip for 4.36
lake build                 # checks every proof and spec, no binary (first time: 11-22 min, see below)
lake build lnginx          # builds the server: .lake/build/bin/lnginx
.lake/build/bin/lnginx     # serves ./html on http://127.0.0.1:8080/ using ./conf/nginx.conf
```

Then open <http://127.0.0.1:8080/>. Stop it with Ctrl-C. Requests are logged to
`logs/access.log` in nginx's `combined` format.

`lake build` checks every proof and spec; most of its time goes to lean-zip's proofs, and later
builds redo only what changed. The kernel check of Drepper's SHA-256-crypt test vector is a
separate library, not part of `lake build` (R16 proves the password hash equal to Drepper's
algorithm for every input instead): `lake build LeanNginxVectors` runs it, about 70 CPU-minutes
in four files of 250 rounds that build in parallel, and up to 5 GB of memory per file. To get the server without checking leannginx's own proofs, skip
`lake build`: `lake build lnginx` took 6 minutes with 4 threads (mostly lean-zip's compressor).
`lake update` also fetches Mathlib's prebuilt files (about 7 GB on disk) through Mathlib's own
update hook; leannginx does not use them (LeanTLS needs Mathlib only for its own proofs).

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

lnginx reads its configuration (with its `include` files, certificates and any
`auth_basic_user_file`) when it starts; there is no `lnginx -s reload`. To apply a change, check it
with `lnginx -t`, then stop every lnginx process (for example `pkill -x 'lnginx|leannginx'`), check with
`pgrep -x 'lnginx|leannginx'` that none is left, and start lnginx again. (`leannginx` is the same
server under the command name of the Debian/Ubuntu package.) If you run the package's service, use
`sudo systemctl restart leannginx` instead.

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

### Debian and Ubuntu package

`SRC/packaging/linux/make-deb.sh` packs the Linux release archive (`build-release.sh`) as
`LeanNginx-linux-x86_64.deb`, without rebuilding: the command `leannginx` (also `lnginx`), the
configuration in `/etc/leannginx/`, and a systemd unit that is not enabled or started:

```sh
sudo apt install ./LeanNginx-linux-x86_64.deb
leannginx -t -c /etc/leannginx/nginx.conf
sudo systemctl enable --now leannginx      # http://127.0.0.1:8080/
```

It does not touch the distribution's `nginx` package (other command, `/etc` folder, service
and port). Details: `SRC/packaging/linux/deb/README.Debian`.

## What works

| Area | Supported |
|---|---|
| Syntax | nginx block syntax, comments, quoted strings, `include` (any number of `*` in the file name, as glob(3); other glob syntax and an `include` with a block are refused), nginx-style `-t` errors |
| Main / events | `worker_processes` (Linux only: SO_REUSEPORT workers), `worker_connections`; `user` is refused (no privilege drop) |
| `http` / `server` | `server`, `types`, `default_type`, `access_log`, `keepalive_timeout`, `server_tokens`, `client_max_body_size`; `listen` (IPv4/IPv6, `default_server`, `ssl`), `server_name` (exact and wildcard), `return` |
| `location` | `=`, `^~`, prefix, `~` and `~*` regex in nginx's order; `root`, `alias`, `index`, `autoindex`, `try_files`, `return`, `error_page`, `add_header`, `proxy_pass`, `proxy_set_header` |
| Access | `allow`/`deny` (IPv4, IPv6, CIDR), `auth_basic` with SHA-256-crypt (`$5$`) user files, `limit_req`, `limit_conn` |
| HTTPS | TLS 1.3 only, ChaCha20-Poly1305, X25519 or P-256 key exchange, ECDSA P-256 or RSA certificates, SNI |
| gzip | `gzip`, `gzip_types`, `gzip_min_length`, `gzip_comp_level`, `gzip_vary` (static files up to 1 MiB) |
| Regex | PCRE-style syntax nginx configurations use (classes, groups, repetition, anchors, lazy forms), captures `$1`…`$9`; unsupported syntax is refused |
| HTTP | HTTP/1.0 and 1.1 (1.2 to 1.9 are read as 1.1, as nginx does), keep-alive, pipelining, `Expect: 100-continue`, chunked request bodies, preconditions (`If-Match`, `If-None-Match`, …), byte ranges, nginx's error pages |
| Proxy | `proxy_pass http://…` with DNS and nginx's URI replacement, `502`/`504`, `Via` with loop detection |

`lnginx -t` never silently ignores a directive. Each one is implemented, accepted as a known
no-op (with a warning if it would change responses in nginx), or refused. The full table, the
list of refusals and the variables supported are in [SRC/DOC/proofs.md](SRC/DOC/proofs.md#what-works-in-full).

## Standards

| Standard | What leannginx does |
|---|---|
| RFC 9110 + RFC 9112 (HTTP/1.1) | 289 MUST-level rules. 183 apply to a web server and reverse proxy. leannginx follows 179 of them: 177 with a proof, 2 implemented and tested but not proved. 4 are not followed or only in part ([SRC/DOC/gaps.md](SRC/DOC/gaps.md), rule by rule in [SRC/DOC/rfc-coverage.md](SRC/DOC/rfc-coverage.md)) |
| RFC 3986 (URIs) | Paths are percent-decoded exactly once and normalised into safe segments (proved) |
| RFC 7617 (Basic auth) | `auth_basic` with nginx's user-file rules; SHA-256-crypt `$5$` hashes only |
| RFC 9846 (TLS 1.3) | Through LeanTLS: TLS 1.3 only, ChaCha20-Poly1305, KeyUpdate; ECDSA signing checked against the RFC 6979 test vector |
| RFC 1952 (gzip) | Through lean-zip: decompressing the output gives back the file (proved over lean-zip's reference code) |
| nginx directives | Of the 765 directive entries in nginx's HTTP and core modules, 37 are implemented in some form, 19 of them proved; 29 are refused on purpose ([SRC/DOC/directive-coverage.md](SRC/DOC/directive-coverage.md), [SRC/DOC/coverage.md](SRC/DOC/coverage.md)) |

The RFC classification is our own reading of the RFCs, made with an AI assistant. It has not
been reviewed line by line by a person.

## What is guaranteed, in plain words

These hold for **every** configuration, **every** request and **every** state of the file system.
The details, with the requirement and theorem for each, are in [SRC/DOC/proofs.md](SRC/DOC/proofs.md).
The 35 primary specs, each a plain-English sentence with the Lean statement it summarises, are
listed in [`specs.csv`](specs.csv) and written in
[`SRC/LEAN/SPECS/LeanNginxSpec/SPECS_FOR_HUMANS`](SRC/LEAN/SPECS/LeanNginxSpec/SPECS_FOR_HUMANS)
(Privacy & Security, Stability, Correctness); the 82 secondary specs state every requirement R1–R77
in full; [`DEPENDENCIES.md`](SRC/LEAN/SPECS/DEPENDENCIES.md) shows which primary uses which.

- **Memory safety.** The server is Lean code. It cannot overflow a buffer or use freed memory.
  This does not cover the C it runs on (see [Assumptions](#assumptions-trusted-not-proved)).
- **Files stay inside `root` and `alias`.** Every path the server looks at, serves or lists is the
  chosen location's `root` or `alias` plus safe path segments. Path traversal is impossible,
  including nginx's well-known `alias` off-by-slash bug (`location /img { alias /data/img/; }` +
  `GET /img../secret`) and an alias without a trailing `/` reaching a sibling folder
  (`location /img { alias /data/img; }` + `GET /img.bak/secret` is 404 here; nginx serves
  `/data/img.bak/secret`, and `lnginx -t` warns about such an alias).
- **Routing cannot skip access control.** A file is served only by the location chosen for its
  URI, and only after that location's `allow`/`deny` and `auth_basic` passed. This holds across
  index files, `try_files`, `error_page` and internal redirects.
- **Requests are parsed and framed exactly.** A request is accepted only if it is well formed and
  its length is unambiguous. The chunked decoder accepts exactly the RFC grammar. On one
  connection, a request body is never read as the next request. This rules out the classic
  request-smuggling tricks (CL/TE, duplicate `Content-Length`, obs-fold).
- **No header injection.** Every header line the server writes is a valid RFC field line. No
  client byte can start a new line. Every redirect stays on the site unless the configuration
  itself names another host.
- **Regex cost is bounded.** The regex matcher never backtracks. Its work per byte is bounded by
  a constant that depends only on the pattern, whatever the URI, so a crafted URI cannot make
  matching slow (no ReDoS).
- **Every 401 carries a challenge.** Every 401 the server sends has `WWW-Authenticate: Basic`.
- **HTTPS carries exactly the HTTP bytes.** Over LeanTLS's model, an HTTPS connection's records
  carry exactly the bytes the server meant to send, and end with `close_notify`.

## Compared with nginx

**Where leannginx is better**

- **Memory safety.** nginx is written in C, where buffer overflows and use-after-free bugs are
  possible. In leannginx's Lean code that whole class of bugs cannot happen.
- **Proved for every input, not tested on some.** Request parsing, location choice, access
  control and path confinement are proved. The location search is proved equal to our
  step-by-step transcription of nginx's documented algorithm.
- **`nginx -t` is stricter.** It refuses directives it does not implement (`satisfy`, `if`,
  `limit_except`, …) instead of ignoring them. It warns about directives that would have no
  effect. It warns when a regex location can answer URIs under a password-protected prefix
  location without that password (nginx allows this silently).
- **Holes nginx has are closed.** `try_files /q/$args.html` cannot serve another location's file
  past its `auth_basic` (nginx serves it). Such a lookup also cannot reveal whether a protected
  file exists. `proxy_pass` cannot be walked out of its prefix with `/admin/..%2Fapi/x`. Regex
  matching cannot be made slow with a crafted URI.
- **gzip.** Smaller output for the test page (17,554 B against nginx's 19,072 B).

**Where leannginx is worse**

- **Speed.** Against nginx 1.31.9 on the same 14-core Apple-silicon laptop (requests per second
  unless noted, keep-alive, access logs off):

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

  HTTPS is the weakest part: ChaCha20 and the handshake arithmetic (X25519, P-256) still run
  as simple, unoptimised Lean. [Where the time goes](SRC/DOC/proofs.md#performance-where-the-time-goes).
- **One core per process.** All socket I/O goes through one libuv event loop. Several worker
  processes need a small C shim (`SO_REUSEPORT`) and work on Linux only.
- **A small part of nginx.** No caching, no HTTP/2 or HTTP/3, no load balancing (`upstream`
  blocks), no `rewrite`/`if`/`map`, no FastCGI, no `https://` upstreams, no WebSockets. TLS 1.2
  clients are refused.
- **Young.** Not audited and not battle-tested.

## Assumptions (trusted, not proved)

The proofs are only as good as what they rest on:

- **The IO shell.** `Main.lean` does the real socket, file and clock work. The connection code
  is proved over a model of these effects; we trust that the real effects behave like the model.
  Timeouts, caches, worker processes, DNS lookups and loading certificates are trusted too.
- **The toolchain and the C.** The Lean runtime and compiler, the C compiler, libuv, and about
  115 lines of hand-written C in [`SRC/NATIVE/reuseport.c`](SRC/NATIVE/reuseport.c) (two functions, each with its
  contract written above it).
- **LeanTLS.** Its TLS 1.3 logic is proved against the RFC 9846 MUST sentences, but it has its
  own trusted base (its IO shell, the compilers, GMP; RSA signing is not constant-time, and
  constant time elsewhere is proved only in an operation model). See
  [its README](https://github.com/Beneficial-AI-Foundation/leantls#readme).
- **lean-zip.** Its proofs are about pure-Lean reference code; the server runs its C primitives
  (five files, 577 lines).
- **Our reading of the sources.** The requirements are our formal reading of the RFCs and the
  nginx documentation. They are not proved against an independent formal model of either. A wrong
  or too-weak requirement is proved just as easily as a right one. The SHA-256-crypt code is
  checked against one published test vector, not proved equal to glibc's `crypt`.
- **The operator's configuration.** leannginx keeps nginx's semantics, including the surprising
  ones. A regex location beats a plain prefix location, so `location ~ \.png$` can answer
  `/vault/x.png` without the password of `location /vault/`. `nginx -t` warns about this; write
  `location ^~ /vault/` to keep regexes out. Behind a load balancer, `allow`/`deny` sees the
  balancer's address. Symlinks are followed.

## Known problems

- **Slow HTTPS**, especially bulk transfer (28.7 MB/s) and new connections.
- **TLS gaps:** TLS 1.3 only, no session resumption, no client certificates, no
  AES-256-GCM; AES-128-GCM works but is very slow, so ChaCha20-Poly1305 is preferred.
- **Four HTTP rules not followed**, all by the reverse proxy, which acts as nginx's does: it
  sets `Host` from the configuration, re-encodes the path, adds no `Via` to responses, and keeps
  HTTP/1.0 keep-alive clients. A few more rules depend on the client's clock or can be broken by
  the configuration (for example `add_header` repeating a field). None of them lets a visitor read
  a protected file. Details in [SRC/DOC/gaps.md](SRC/DOC/gaps.md).
- **Timeouts are fixed.** `keepalive_timeout` is applied; the other timeout directives are
  accepted with a warning and ignored, and built-in 60-second limits apply.
- **Rate limits** (`limit_req`, `limit_conn`) key on the client address only and need
  `worker_processes 1`.
- **Each password check costs CPU** (tens of milliseconds for a long password) unless
  `limit_req` limits the attempts. The amount of work is the same for every user name, but time
  itself is not modelled.
- **Behaviour that differs from nginx on purpose**, such as `try_files` not serving another
  location's file (it hands the request to that location: at once when that location is
  protected, otherwise only when the file also exists under the current location's root, so a
  file there decides whether the hand-off happens), exact file-name case on macOS, and the proxy sending a
  normalised path.

The full list is in [SRC/DOC/proofs.md](SRC/DOC/proofs.md#not-done-yet).

## Next steps

1. Faster TLS: give ChaCha20, X25519 and P-256 fast versions proved equal to the simple ones, as
   was done for Poly1305 (which made HTTPS bulk transfer 5x faster).
2. More of TLS (in LeanTLS): session resumption, AES-256-GCM, a fast AES-GCM, or verified fast
   primitives through FFI with the protocol logic kept in Lean.
3. Multi-core everywhere: workers on macOS, and rate-limit state shared between workers.
4. Close the four HTTP gaps and prove the two rules that are implemented but not proved.
5. A person reviews the RFC classification; later, an independent formal model of the RFC
   sections to prove the requirements against.
6. More of nginx: `rewrite`/`if`/`map`, `upstream` blocks, `expires`, custom `log_format`, named
   locations, upstream keep-alive, `https://` upstreams.
7. Drop the lean-zip patch once lean-zip supports Lean 4.36.
8. Merge the current integration work into `main`, tag a release, and get an outside security
   review.

## Repository layout

The repository follows the VeriApps layout. One Lake project at the root, three libraries:

- `SRC/LEAN/CODE` (library `LeanNginx`, and the `lnginx` executable from `Main.lean`): the
  server. It imports no spec and no proof.
- `SRC/LEAN/SPECS` (library `LeanNginxSpec`): what is promised. `LeanNginxSpec/SPECS_FOR_HUMANS`
  holds the primary specs, `LeanNginxSpec/SECONDARY_SPECS` the requirements R1–R77 stated in full,
  and `LeanNginx/Vocab/*` and `LeanNginx/ShellModel.lean` the definitions they are stated in
  (written for the specs, e.g. nginx's location search as documented). SPECS imports only CODE.
- `SRC/LEAN/PROOFS` (library `LeanNginxProofs`): the proofs. `LeanNginxProofs/` proves each spec
  under the same name; `LeanNginx/Requirements.lean` (R1–R77), the suites `LeanNginx/Spec*.lean`,
  the lemmas `LeanNginx/Proofs/*` and the axiom audit `LeanNginx/Audit.lean` are what they cite.
- `SRC/NATIVE/reuseport.c` (the hand-written C), `SRC/DOC` (documentation), `SRC/TOOLS`
  (`specs_csv.py`, `SpecGraph.lean`), `SRC/packaging` (release builds for VeriLib),
  `SRC/LEAN/patches` (lean-zip's Lean 4.36 patch; a LeanTLS patch for VeriLib's checker only).
- At the root, because the server and its checks find them there: `conf/` and `html/` (the
  default site, served from the `-p` prefix), `scripts/` (smoke test, generators), `audit.sh`, `specs.csv` and `veriapps-build.toml`.

Module names did not change in the move (`LeanNginx.Route`, `LeanNginx.SpecCore`, …).

## More

- [SRC/DOC/proofs.md](SRC/DOC/proofs.md): the contract (all requirements), what is proved, how the code
  is built, penetration tests, the full feature table and the full not-done list
- [SRC/DOC/gaps.md](SRC/DOC/gaps.md): the HTTP rules leannginx does not follow, in plain words
- [SRC/DOC/rfc-coverage.md](SRC/DOC/rfc-coverage.md): every MUST of RFC 9110 and RFC 9112, with status
  and evidence
- [SRC/DOC/coverage.md](SRC/DOC/coverage.md): how much of nginx and of HTTP is covered, and what
  "proved" does and does not mean
- [SRC/DOC/directive-coverage.md](SRC/DOC/directive-coverage.md): every nginx directive and its status
- [SRC/DOC/function-audit.md](SRC/DOC/function-audit.md): every function and the theorems about it
- [`SRC/LEAN/PROOFS/LeanNginx/Requirements.lean`](SRC/LEAN/PROOFS/LeanNginx/Requirements.lean): the contract itself, including
  what is outside it
- <https://hackme.click/>: a public test target running leannginx

## License

MIT. `conf/mime.types` lists the common types from nginx's file of the same name.
