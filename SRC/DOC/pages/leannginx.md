# leannginx: an nginx-compatible web server, written in Lean and proved

leannginx reads nginx configuration files and serves web pages over HTTP and HTTPS. It is written in Lean 4 and compiled to native code through C. The decisions about a request (whether it is well formed, where it ends and the next one starts, which `server` and `location` handle it, which file on disk answers it, and who may see it) are made by pure Lean functions with specifications that `lake build` checks. The code that moves bytes between those functions and the network and disk is small and unverified: socket I/O, timers, reading files, and the TLS handshake library. HTTPS comes from [LeanTLS](/r/OWNER/leantls), which implements TLS 1.3 as RFC 9846 specifies it (with automatic KeyUpdate) and whose server side was written for this project, and gzip from [lean-zip](https://github.com/kim-em/lean-zip), a DEFLATE implementation proved to round-trip.

```stats
{
  "items": [
    { "value": "74", "label": "Requirements in the contract", "hint": "1258 theorems checked by lake build; no sorry, no native_decide" },
    { "value": "~130", "label": "Lines of hand-written C", "hint": "two functions with stated contracts: SO_REUSEPORT bind + socket abort; lean-zip adds 577 lines of trusted C for gzip" },
    { "value": "235", "label": "End-to-end checks", "hint": "HTTP, HTTPS, gzip, regex, proxy, hostile requests and configurations" },
    { "value": "~9.7k", "label": "Requests per second", "hint": "129 KB page, keep-alive, 50 clients, laptop" }
  ]
}
```

```cards
{
  "repos": ["OWNER/leannginx", "OWNER/leantls"],
  "variant": "green"
}
```

## The main theorem

nginx maps a URL to a file by appending the request path to a `root` or `alias` directory. Getting that wrong is a classic source of path traversal. nginx itself is safe, but a common configuration mistake is not: `location /img { alias /data/img/; }` lets `GET /img../secret` read `/data/secret`.

In leannginx the router is a pure function that returns a small program of `stat` questions; the server answers them with real `stat` calls. The specification quantifies over every possible answer, so it holds whatever is on disk:

```latex
\forall\, \mathit{cfg}, \mathit{req}, \mathit{fs}:\quad
\mathrm{path}(\mathrm{route}(\mathit{cfg}, \mathit{req}, \mathit{fs})) =
\mathit{base}(\ell) \,/\, s_1 / \cdots / s_n,
\qquad s_i \notin \{\varepsilon, \texttt{.}, \texttt{..}\},\ \texttt{/} \notin s_i
```

where ℓ is the location the request matched and base(ℓ) is its `alias`, or else its effective `root` (nginx lets the rest of the URI continue the last name of an `alias` without a trailing `/`, so `/img.bak/secret` under `location /img { alias /data/img; }` would be `/data/img.bak/secret`, beside the alias; leannginx answers such a request 404 and `nginx -t` warns about the alias, so base(ℓ) is the alias itself: `route_alias_leaves`). This is `LeanNginx.Spec.route_confined`. The `/img..` request from above finds nothing (`vector_alias`).

## Why this matters

A test suite checks the inputs someone thought of. Attackers look for the next one: another encoding, an odd space, an unusual combination of headers. Here the claims are theorems about *every* request, *every* configuration and *every* state of the disk, and the build fails if one of them stops being true. The claims proved are the ones web servers are actually attacked through:

| Attack | Usually | In leannginx |
|---|---|---|
| Path traversal (`../`, `%2e%2e`, the `alias` off-by-slash) | a recurring bug, often caused by configuration | proved: every path the server looks at or serves lies under the `root` or `alias` of the location that selects it (after an index file, `try_files` or `error_page` redirect, the location the redirected path selects), for every request and every state of the disk (R7, R29). Trusted: the shell opens the path it is given; symbolic links are followed. |
| Request smuggling (`Content-Length` vs `Transfer-Encoding`) | serious vulnerabilities in proxies and load balancers | proved: ambiguous framing (`Content-Length` with `Transfer-Encoding`, two different `Content-Length`s) is refused with 400 and the connection closed, and the requests answered on a connection are, in order, consecutive pieces of the byte stream, each ending where its own framing says (R1, R30, R34, R42a). An upstream that misframes its response cannot desynchronise the client connection (R42c). Trusted: the shell's loop does the I/O the step function says. |
| Header injection (CR/LF in a header) | a classic in redirects | proved: every header the pure layer renders (`renderHead`) has no CR or LF in a name or value (R18), including relayed upstream fields. Trusted: the shell writes only rendered heads. |
| Wrong `location` chosen | a silent misconfiguration | proved equal to our step-by-step transcription of nginx's documented algorithm (its faithfulness to nginx is checked by reading and testing, not by Lean): exact match, longest prefix, first matching regex unless the prefix is `^~`; `nginx -t` warns when a regex location would answer URIs under a protected prefix without its protection |
| Regex denial of service | a known risk with backtracking engines | the matcher never backtracks, is proved to accept exactly the regex's language, and is proved to hold one of finitely many states per pattern, so the work per byte is bounded by a constant of the pattern (which can be large for a large, ambiguous operator-written regex; patterns are capped at 10,000 nodes) |
| Corrupted compressed responses | rare, but invisible until a user reports it | lean-zip proves that decompressing the output gives back the input, for every input; the proof is about lean-zip's pure-Lean reference code, and the binary runs lean-zip's C primitives, which are trusted |

The `alias` case is worth singling out: in nginx it is a configuration mistake, not a code bug. In leannginx even a careless configuration cannot make a path outside the directories it names (symbolic links inside them are followed, as in nginx).

There is almost no hand-written C: one small shim (`SRC/NATIVE/reuseport.c`, ~114 lines) for SO_REUSEPORT and aborting a write that a slow reader has stalled, until Lean's `Std.Async` provides them; LeanTLS has none. nginx is well over 100,000 lines of C, and memory-safety bugs (buffer overflows, use-after-free) are its main source of vulnerabilities. Lean code cannot have them: memory is managed by the runtime, and the C is generated by the compiler. That leaves the Lean runtime, libuv, `SRC/NATIVE/reuseport.c` and lean-zip's C: five files, 577 lines, which the gzip path runs. Each lean-zip primitive has a pure-Lean reference that its proofs are about; lean-zip calls the C trusted to refine it. The decisions (is this request valid, which location handles it, which file answers it) are made by pure, specified Lean. The unspecified `Main.lean` moves bytes between sockets, TLS and files. The decisions it used to make itself (the internal-redirect loop, `error_page`, where each request on a connection starts and ends, keep-alive, which headers an error response carries, how an upstream's reply is framed and relayed, the client address, the request's variables, the user files and the TLS certificate) are now pure functions with theorems; what is left in it is mostly I/O: sockets, enforcing timeouts, file reads, caches and the TLS handshake, and it is trusted to do what the proved step functions say. A few decisions are still made there and are trusted too: the `-p` prefix string (resolving relative `root`/`alias` paths against it, `absolutize`, is pure and proved, R46), the exact-name check on case-insensitive file systems, building one listener per address and port (which merges `ssl`), loading the TLS certificates, and choosing the upstream's address.

And it is used like nginx: it reads the same configuration files, so the two can be compared directly.

**Where it is not better than nginx:** it is slower (see Performance below), TLS is 1.3-only with one cipher suite, and nobody has audited it. It is good for local development and demos. On the open internet, nginx is still the right choice for now. leannginx is not a replacement for nginx. It shows that the part of a web server that decides security questions can be proved correct, not just tested.

## The contract

The promises are collected in one short file, `LeanNginx/Requirements.lean`: 75 requirements that a person can read in an afternoon. Each is a plain sentence with its source (an RFC section, the nginx documentation, a CWE), followed by the exact Lean statement, written out in full and proved by the specification. On this page they are the top-level theorems `R1_request_head` … `R77_dispatch` (R1–R64 and R67–R77; R40 and R42 are four theorems each, R40a–R40d and R42a–R42d). The file also says, just as plainly, what is **outside** the contract: the IO shell (socket I/O, enforcing deadlines, file reads, caches, TLS handshake), the effects the connection code runs on (R43–R45 prove that code over a model of them), the file-system model (symlinks are followed), the two header values the shell chooses (`Date` and relayed upstream values), what the regex proofs do not reach, and features that `nginx -t` refuses instead of implementing.

| | Requirement |
|---|---|
| R1–R2 | A request is accepted only if well-formed and unambiguously framed (no duplicate `Host` or `Authorization`); nothing a client sends can start a new line |
| R3 | A path is decoded exactly once, into safe segments; `$uri` is stable and same-origin |
| R4–R6 | The location is chosen by nginx's documented algorithm as we transcribed it (`selectLocation` equals `nginxSelect` for every configuration and URI); exact wins; the regex matcher is exact, the translation from PCRE syntax is proved for anchors, alternation, literals, `~*` and classes, and the matcher holds one of finitely many states per pattern |
| R7–R13 | No path traversal; files outside the tree cannot change the answer; `root`, `alias`, `autoindex`, `try_files` and internal redirects do what the nginx docs say, except the deviations listed in [Not done yet](https://github.com/Beneficial-AI-Foundation/leannginx/blob/main/docs/proofs.md#not-done-yet) |
| R14–R16 | A file is served only by the location chosen for the URI, and only if its `auth_basic` passed; no content without access. A regex location can take URIs from a plain prefix location, as in nginx, and `nginx -t` warns when it would skip that location's protection. Credentials accepted exactly by nginx's rule for `$5$` hashes (the user file read line by line, first line for the user wins), SHA-256-crypt proved equal to Drepper's algorithm, written step by step in Lean, for every password, salt and number of rounds, a bounded buffer |
| R17 | The upstream gets the routed path (with a URI part in `proxy_pass`: that part in place of the location's prefix, R53), and no CR, LF or space can reach its request line |
| R18–R23 | No response splitting; every response the server builds says where it ends (a chunked or close-delimited upstream body is relayed until the connection closes); ranges inside the file; 304 rules; gzip lossless and refused for `gzip;q=0`; listings inert |
| R24–R26 | A connection reaches only the servers of the address it was accepted on (`listen 127.0.0.1:…` is not reachable from another address, whatever the `Host`); among them the server block is chosen in nginx's order, and the choice is determined; `$server_name` from the configuration, `$request_uri` always origin-form (a `//host/…` value is collapsed to one `/` in a `Location`, R33); small RFC MUSTs |
| R27–R28 | The configuration means what its text says; `nginx -t` refuses unknown and misplaced directives, the access-control directives it does not implement (`satisfy`, `limit_except`, `if`, …), `user`, duplicate locations and variables it does not implement instead of ignoring them. Timeout knobs such as `client_header_timeout` are accepted silently and the built-in 60 s applies |
| R29 | `auth_basic` and confinement hold across index files, `try_files` and `error_page`, end to end |
| R30 | Request framing follows RFC 9112 (the head ends at its first empty line, one unambiguous body length), so a front proxy that follows the same rules frames requests the same way; bare-LF heads are accepted, which a stricter front proxy may frame differently; keep-alive announced as decided when the head is written, and the connection closed when a relayed body ends early |
| R31 | Proxy heads unambiguous in both directions; a 1xx is never taken as the final answer; chunked bodies decoded exactly |
| R32 | Error answers keep `Allow` and `WWW-Authenticate` through `error_page`; log lines cannot be forged |
| R33 | Every `Location` keeps only printable bytes and is a path with exactly one leading `/` (`GET //evil.com/` with `return 302 $request_uri` answers `/evil.com/`), an absolute URL whose host the configured text wrote, or a relative path; `nginx -t` refuses `$server_name` in a redirect of a nameless server |
| R34 | Chunked request bodies end exactly where the RFC 9112 grammar says, within limits (strict decoder, sound and complete for sizes of 1–16 hex digits, extensions up to 4 KiB and trailers up to 32 KiB); body limit enforced throughout; forwarded upstream with `Content-Length` |
| R35 | Proxy manners: no forwarding loops (`Via`, 508; `nginx -t` refuses a `proxy_pass` to the server itself), `Max-Forwards` for `OPTIONS`, `TRACE` never proxied, 1xx relayed to HTTP/1.1 clients only |
| R36 | `proxy_set_header`: an empty value removes the field, any other value replaces the client's exactly once; the upstream head stays unambiguous |
| R37 | Preconditions evaluated exactly in RFC 9110 §13.2.2's order; a 304 carries what its 200 would |
| R38 | 421 when the TLS certificate's server is not the `Host`'s (or `https://` without TLS); `Last-Modified` never in the future; 205 without content; `Range` only for GET and HEAD; 414 for a too-long request line; `-t` refuses `ssl` and plain `listen`s on one address and port |
| R39 | `allow`/`deny`: the first matching rule decides; a refused client gets 403 before `auth_basic` and no content of that location; the client is the TCP peer, converted by a proved function |
| R40a–R40d | RFC 9110/9112 MUSTs of the pure layer: accepted target forms, field limits and trimming, well-formed generated heads, and a proxy that forwards other fields unchanged and in order and relays the upstream's fields in order, minus `Date`, `Server`, `X-Accel-Redirect` and hop-by-hop fields, plus `add_header` lines on 2xx/3xx |
| R41 | An unusable request line (HTTP/0.9's `GET /path` included) is refused as soon as it is complete, with the status the whole head would get; a file location answers 405 to a standard method it does not allow and 501 to an unknown one |
| R42a–R42d | The connection loop's decisions are proved step functions: the requests answered on a connection are consecutive pieces of the byte stream, each ending where its own framing says; sizes and deadline values are bounded; an upstream body cannot desynchronise the client connection; the client address, the request's variables, the user files and the TLS certificate reach the proofs through named functions. Trusted: that the shell's loops do the I/O the steps say |
| R43 | The whole connection, run over a model of the network, disk and clock in which anything can happen: each request is read exactly and answered as the proved functions decide, every head carries `Date`, `Server` and an honest `Connection` field, 1xx only to HTTP/1.1, keep-alive only after a head that said so, exactly one close at the end; on an `ssl` port everything goes through TLS. Trusted: that the real effects do what the model's do |
| R44 | A file range is written exactly as its bytes are on disk |
| R45 | The proxy: one connection attempt, one request written once and first, the upstream closed last; the client gets interim heads, then a 502/504 page or one head followed by exactly the relayed body |
| R46 | `root`, `alias`, `auth_basic_user_file` and the location heads, after the `-p` prefix, are what the configuration text says; the deployed hackme.click configuration is checked in full |
| R47 | Dates are RFC 9110 IMF-fixdates; a `Range` of another unit is ignored; proxied answers are not evaluated against preconditions |
| R48–R54 | Ranges and multipart answers, the HTTP/1.1 upstream with re-chunked relay, nginx compatibility, `proxy_pass` URI confinement, `-t` warnings for every knob without effect |
| R61 | Fields the server does not act on change nothing (non-interference): `Upgrade`, a request's `Content-Range`, `If-Range` on answers without range support |
| R62 | The proxy forwards conditional fields and frames an upstream status by its class |
| R63 | `100 Continue` is sent as soon as the head is complete, before any content is read |
| R64 | On an `ssl` port every HTTP byte goes to the TLS link as application data, then exactly one `close_notify` |
| R67 | The shell's limiter I/O, proved over the model of its effects: the clock it asks with, the delay it waits, every place given back |
| R68 | Regex captures `$1`…`$9` without backtracking: the same matches as the location's regex, PCRE's captures, a constant bound on the machine's threads |
| R69 | A full `limit_req` list evicts its least recently written state into a debt, so no client's bound (R55) breaks |
| R70 | Every field line the server writes is an RFC `field-line`, whatever bytes the configuration, client or upstream supplied |
| R71 | Weak tags for files changed this second, `Vary` on 206, conditionals ignored for CONNECT/OPTIONS/TRACE, no connection-specific field from `add_header` |
| R72 | Every 401 the server answers carries `WWW-Authenticate: Basic realm=…`, across internal redirects and `error_page`s: `auth_basic` is the only source of the server's own 401s; `-t` refuses `return 401` and `limit_*_status 401`, `try_files =401` answers 500 |
| R73 | Over LeanTLS's model (the interpreter the server runs), the bytes on the wire of an HTTPS connection are records whose application data is exactly the HTTP bytes it sent, also across LeanTLS's automatic KeyUpdate (RFC 9846), the only other records being KeyUpdates, ending with `close_notify`; the socket is shut down only after `Conn.close` |
| R74 | Every request target sent upstream is at most 8192 bytes, the longest the server reads itself; a longer one after re-encoding is 414 |
| R75 | The upstream `Host` is the configured upstream's or a valid authority; a `proxy_set_header Host` value that is not one is replaced by the configured host |
| R76 | A TLS certificate is chosen only among the servers listening on the connection's own address and port: a loopback-only server's certificate is never sent on another address, whatever the SNI name |
| R77 | The shell sends a file answer, a listing or a proxied request with exactly the file, folder, upstream and target the proved functions decided |

Writing the contract down was itself a review, and it found five real bugs, now fixed and each covered by a new theorem: a CR/LF injection into proxied request lines through a `try_files` fallback query; regex anchors applied to a whole alternation (`^/private|\.bak` missed `/x/file.bak`, so a `deny` location written that way served the file); `$server_name` taken from the client's `Host` (an open redirect through the usual `return 301 https://$server_name$request_uri`); `return 204 "x"` sending a body and a 416 without `Content-Length` (keep-alive clients read the next response from the wrong place); and the first instead of the longest wildcard `server_name` winning.

A second review (30 November 2026) went through every function of the pure layer, added R27–R33 and moved the remaining decisions out of the IO shell. It found sixteen more bugs, all fixed with theorems. The most serious were fail-open: a quoted regex location (`location ~ "^/admin/\d+"`) lost its backslash and never matched, so its `auth_basic` never applied; a duplicate `location /a` shadowed the first one's `auth_basic`; and regex `$` did not match before a final newline as PCRE does, so `GET /admin%0A` skipped `location ~ ^/admin$`. Others: `$request_uri` kept an absolute-form target (an open redirect), `gzip;q=0` was ignored, POSIX classes were misparsed, `try_files =code` took its status from the request, `error_page` dropped `Allow` and `WWW-Authenticate`, chunked and 1xx upstream answers were relayed raw, a 502 could follow an already sent head, there was no upstream connect timeout, `add_header` was missing on proxied responses, the error log could be injected into, the user file did not use a user's first line as nginx does, and `keepalive_timeout 0` still announced keep-alive.

A third review (11 December 2026) tested the requirements against mutants of the code and against nginx-tests, and moved the connection loop and what the shell takes from outside into the pure layer (R42a–R42d). It found: R4 accepted a location choice that never picked a plain prefix location (R4 is now equality with our step-by-step transcription of nginx's documented algorithm); a regex location without `auth_basic` silently took `/vault/x.png` from `location /vault/`, as nginx does (`nginx -t` now warns); `GET //evil.com/` with `return 302 $request_uri` sent a scheme-relative `Location` to another site, and `https://$server_name$request_uri` in a nameless server did the same (every `Location` now goes through `redirectLocation`, and `nginx -t` refuses the nameless case); `listen` addresses were ignored, so a server on `127.0.0.1` answered any client that sent its name (each connection now sees only the servers of its local address); chunked upstream bodies had a lenient decoder of their own (they now use the strict one); and the regex work bound was argued, not proved (it is now proved).

## What is proven

**For all inputs:**

- **Request heads (RFC 9112).** Methods and header names are tokens; header values contain no NUL, CR or LF, so they cannot inject headers anywhere they are copied. `Transfer-Encoding` is accepted only as `chunked` alone on HTTP/1.1 without `Content-Length`, every `Content-Length` agrees with the length used, and the chunked decoder accepts exactly the grammar (a bare LF is refused), which rules out CL/TE request smuggling. Hosts contain no `/`, quotes or angle brackets.
- **Paths.** Every segment of a normalised path is safe, whatever the client sent, percent-encoded or not. Percent-decoding inverts percent-encoding, and encoded output contains no CR, LF, space, quote or `<>`. A request path is decoded exactly once: `try_files $uri $uri/ …` can only serve the file named by the URI its location and `auth_basic` were selected on, and internal redirects (index files, the `try_files` fallback) are not decoded again, so a double-encoded path cannot reach another location's files.
- **Locations.** The choice is nginx's documented search, written step by step by us from the nginx `location` documentation and proved equal to `selectLocation` for every configuration and URI: an exact `=` location always wins, a chosen prefix location is the longest matching one, a chosen regex location is the first matching one in configuration order, a `^~` longest prefix beats every regex. `nginx -t` warns when a regex location can answer URIs under a plain prefix location without its `auth_basic` or `allow`/`deny`; without a warning, those URIs are refused at least as that location refuses them.
- **Servers.** A connection reaches only the servers of the local address it was accepted on, and among them the server is chosen in nginx's order (first exact name, first longest wildcard, `default_server`, first server); the TLS certificate is picked among the same servers.
- **Regex.** `regexMatches_iff`: the matcher accepts a URI if and only if the URI is in the language of the regex, as defined by the textbook inductive semantics. The translation from nginx's PCRE syntax is proved for anchors (with PCRE's `$`), alternation, literals, case-insensitive `~*`, repetition and character classes. The matcher's state after any input is one of an explicit finite list computed from the pattern (`regex_finite_states`), so its work per byte is bounded by a constant of the pattern.
- **Configuration.** If `nginx -t` accepts a configuration, the `auth_basic` guarding each location is the one written nearest to it, servers and locations keep their text order, and every directive is implemented or a listed no-op; access-control directives that are not implemented are refused.
- **The whole answer.** Access control and confinement hold across internal redirects and `error_page`; request framing, keep-alive, the proxy's heads in both directions and log lines are specified; every `Location` the server sends is a path on this site, an absolute URL whose host the configuration wrote, or a relative path.
- **The connection loop.** The requests answered on one connection are, in order, consecutive pieces of the byte stream, each ending where its own framing says, so a request body is never read as a request; conflicting framing is refused and the connection closed. A proxied body is relayed exactly as its framing says, and the client connection is kept only when it was completely framed.
- **gzip.** `gzip_roundtrip` (lean-zip's theorem): decompressing what the encoder produces returns the file. It is about lean-zip's pure-Lean reference code; the binary runs lean-zip's C primitives, which are trusted. Compression is only used for clients that accept it and never for range requests.
- **TLS on the wire** (R73, over LeanTLS's model): what the server sends on an HTTPS connection is exactly its HTTP bytes as application data, then `close_notify`.
- **TLS** (in LeanTLS): the server accepts only TLS 1.3, ChaCha20-Poly1305, a signature scheme the client offered and a well-formed key share it sent; ECDSA signing reproduces the RFC 6979 test vector; client and server hello messages parse with each other's parser.
- **Responses.** Header names and values written to the wire contain no CR or LF; autoindex names are HTML-escaped; byte ranges lie inside the file and `Content-Length` equals the number of bytes sent.

**Concrete vectors**, checked by the kernel: malformed and hostile request heads, URI normalisation including encoded traversal and `%00`, the full `location` example from the nginx documentation (including its `~*` regex), regex syntax and errors, `Accept-Encoding`, end-to-end routing on a test server and file system (index files, directory redirects, autoindex, `return`, 404, 405, `alias`), byte ranges, the RFC 9110 date example, ETags, server names, variables and configuration parsing.

## What it does

It reads `nginx.conf` with `include`, `server`, `listen` (with `ssl`), `server_name` (exact and wildcard), `location` (`=`, `^~`, prefix, `~` and `~*` regex), `root`, `alias`, `index`, `autoindex`, `try_files`, `return`, `error_page`, `add_header`, `proxy_pass`, `ssl_certificate`/`ssl_certificate_key` (ECDSA or RSA, chosen per name by SNI), `gzip`/`gzip_types`/`gzip_comp_level`, and the usual variables (`$uri`, `$host`, `$args`, `$scheme`, …). It speaks HTTP/1.0 and 1.1 with keep-alive and pipelining, over TCP or TLS 1.3, supports conditional requests (`ETag`, `If-Match`, `If-None-Match`, `If-Modified-Since`, `If-Unmodified-Since`, `If-Range`, evaluated in RFC 9110's order) and byte ranges, and writes nginx's `combined` access log. `lnginx -t` tests a configuration with nginx-style error messages.

## What the code is made of

The pure program parses, routes, matches regexes and builds responses. The IO shell, `Main.lean`, moves bytes (sockets, TLS, file reads, the clock and logs) and makes the few decisions listed under "What you still have to trust". The requirements, specs and proofs are larger than the program they are about.

## Performance

Measured against nginx 1.31.9 on the same 14-core laptop, with the same files and configuration (requests per second unless noted):

| Scenario | leannginx | nginx, 1 worker | nginx, 14 workers |
|---|---:|---:|---:|
| `return 200` | 23,435 | 107,474 | 106,343 |
| 628 B file | 17,494 | 38,150 | 42,171 |
| 129 KB page | **9,674** | 5,219 | 11,387 |
| 129 KB page with gzip | **12,256** | 5,291 | 31,386 |
| HTTPS `return 200` | 7,836 | 88,366 | 73,589 |
| HTTPS, one 50 MB file | 28.7 MB/s | 537 MB/s | 541 MB/s |

On small requests nginx is about 2 to 5 times faster over HTTP (628 B file: 2.2x one worker; `return 200`: 4.6x) and about 11 times faster over HTTPS (`return 200`: 88,366 vs 7,836); HTTPS bulk transfer is about 19 times faster. Lean's async library runs all socket I/O through a single event loop, while nginx runs one process per core. leannginx beats a single nginx worker on larger pages and on gzip, where lean-zip also produces 8% smaller output than zlib.

Verification is what made one of the optimisations safe. LeanTLS's Poly1305 now runs a 26-bit-limb implementation that is about 50 times faster than the arbitrary-precision specification, and `Poly1305.macFast_eq` proves the two equal for every key and message. The compiler swaps in the fast version through `@[csimp]`, while every theorem keeps talking about the simple one. HTTPS bulk transfer went from 5.7 to 28.7 MB/s.

```latex
\forall\, k, m:\quad \mathrm{macFast}(k, m) = \mathrm{mac}(k, m)
```

## What you still have to trust

- **The Lean kernel**, which checks the proofs.
- **The Lean compiler, the C compiler, the runtime and libuv** (under `Std.Async`).
- **lean-zip's C primitives** (five files, 577 lines, run by the gzip path): lean-zip's proofs are about their pure-Lean references, and lean-zip calls the C trusted to refine them.
- **lean-zip's `bv_decide` proofs**, which trust Lean's compiled proof checker; only the gzip theorem depends on them, and the axiom audit enforces that.
- **The IO effects (`Main.lean`) and the TLS connection loop**, which are not specified. The connection code itself is proved over a model of its effects (R43–R45); trusted is that the real effects behave as the model's: reads return the next bytes, a timeout, the peer's close or an error; writes send their bytes or fail; on TLS, what LeanTLS's write, read and close put on the wire is proved over LeanTLS's model (R73), and trusted is that LeanTLS's socket effects deliver what that model says (LeanTLS's own trusted base); `stat`, file reads and directory listings answer from the disk; the clocks; connecting to the upstream. Also socket I/O (`Std.Async`, libuv, the two functions of `SRC/NATIVE/reuseport.c`, each with its contract), the sweeper that enforces the deadlines, LeanTLS, and the decisions the shell still makes: the `-p` prefix string (resolving `root`/`alias` against it is proved, R46), the exact-name check on case-insensitive file systems (`statPath`, `exactNames`, `caselessDir`), building the listeners per address and port (`uniq`, which merges `ssl`), loading the TLS certificates and mapping them to servers, the upstream's DNS lookup and address choice, `listDir`, the socket address reads, the worker processes, the small-file cache with its stat-to-read race, reading the files `include` names (which names a `*` pattern matches is proved to be glob(3)'s rule, `globMatch_iff`; an `include` with a block or with other glob syntax is refused), and the `worker_connections` cap. `scripts/smoke.sh` checks them end to end with 291 checks, including hostile requests, HTTPS with ECDSA and RSA certificates, SNI, a TLS 1.2 client being refused, a client-requested KeyUpdate, gzip, regex locations and 500 parallel downloads.
- **Side channels.** LeanTLS's field arithmetic is written to be constant-time (LeanTLS's claim); no theorem here is about timing.
- **The file system.** Symbolic links are followed, as in nginx's default.

## Not built

- HelloRetryRequest, AES-GCM, session resumption, HTTP/2; named locations, `rewrite`, `if`, `map`, `upstream` blocks.
- Transfer codings other than `chunked` on requests (501).
- `proxy_pass` speaks HTTP/1.1 to the upstream (with `Connection: close`) and keeps the client connection only when the upstream's body length is known.

Source: [github.com/Beneficial-AI-Foundation/leannginx](https://github.com/Beneficial-AI-Foundation/leannginx)
