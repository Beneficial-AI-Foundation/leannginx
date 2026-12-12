# leannginx — nginx-compatible web server in Lean 4, with specs

## Workflow
- Lean 4.36.0 (LeanTLS's), no Mathlib in leannginx (LeanTLS's proof-only lib LeanTLSMath needs it:
  fetched, never built). lean-zip's pinned commit declares 4.35; `scripts/patch-deps.sh` applies
  `patches/lean-zip-2f7a63f-lean-v4.36.patch` (three proofs) to `.lake/packages/lean-zip`. Builds
  locally on macOS: `lake build` checks every proof and spec (the default target is the
  `LeanNginx` library only — probe-lean loads default targets); `lake build lnginx` builds the
  server binary.
- Dependencies: LeanTLS (HTTPS; its server side lives in that repo: `LeanTLS/Server.lean`,
  `ServerMessages.lean`, `Sign.lean`, specs in `LeanTLS/Spec/Server.lean`) and lean-zip (gzip).
  Always `lake update --keep-toolchain` (with `MATHLIB_NO_CACHE_ON_UPDATE=1`), then
  `scripts/patch-deps.sh`; LeanTLS is pinned by GitHub URL (a local checkout may stand in on a build
  host, never committed).
- `scripts/smoke.sh` is the end-to-end check of the binary (ports 18089 HTTP, 18091 HTTPS with
  throwaway openssl certificates, python upstream on 18090, 18093; `SMOKE_PORT=N` moves them to
  N..N+4, to run beside another smoke run). Run it after touching `Main.lean`. The listen-address
  checks need `127.0.0.2` to be a local address (Linux; skipped elsewhere).
- The default site is `conf/nginx.conf` + `html/`; `.lake/build/bin/lnginx` serves it on
  http://127.0.0.1:8080/.

## Architecture
- Pure, specified: `Bytes`, `Uri`, `Http`, `Regex`, `Config`, `Route`, `Response`, `Auth`,
  `Crypt` (SHA-256-crypt), `Serve` (the answer with internal redirects and `error_page`, request
  framing, keep-alive, the connection loop's steps `connStep`/`chunkNext`, the shell's inputs
  `clientOf`/`requestVars`/`usersFor`/`pickIdentityBy`, file plans, log lines), `Chunked` (strict
  decoder for chunked request bodies, `chunkFeed`), `Proxy` (upstream request/response heads,
  `upHeadStep`, the body relay `RelaySt.feed`) (all on `Bytes := List UInt8`). IO shell: `Main.lean` only (sockets via `Std.Async`,
  files, clock, logs, `include` expansion). Keep decisions out of `Main.lean`: anything that
  decides a status code, a header, or a file path belongs in the pure layer with a spec.
- Specs, all in namespace `LeanNginx.Spec`: `Spec.lean` (the original suite), `SpecConfig.lean`
  (elaboration faithful to the text, closed world), `SpecCore.lean` (Http/Uri/Route/Response in
  depth), `SpecServe.lean` (serve loop, framing, proxy, logs), `SpecAuthRegex.lean` (auth, crypt,
  regex translation), `SpecAccess.lean` (`allow`/`deny`), `SpecProxy2.lean` (proxy manners,
  `proxy_set_header`), `SpecRfc.lean` (RFC MUSTs of the pure layer), `SpecChunked.lean` (chunked
  request bodies: sound and complete decoder, framing, proxy), `SpecCond.lean` (preconditions in
  RFC 9110 §13.2.2 order, HTTP dates, 421, 205, 414), `SpecReqLine.lean` (request lines refused
  at once, 405 or 501 by method), `SpecConn.lean` (the connection loop, the proxy relay and the
  shell's inputs, R42), `SpecVhost.lean` (local address, nginx's server order, `Location`,
  `parseVersion`), `SpecFeat.lean` (ranges and multipart answers, the HTTP/1.1 upstream and re-chunked relay,
  dates and tag lists, nginx compatibility, `proxy_pass` URI confinement, `-t` warnings, R48–R54),
  `SpecFeat2.lean` (`limit_req`/`limit_conn`, the order of the checks, zone memory, refusals by
  `-t`, the cost of `auth_basic`, R55–R60; supporting `Proofs/Limit.lean`, `Proofs/AuthCost.lean`),
  `SpecRouting.lean` (location choice equal to nginx's documented algorithm,
  regex locations over protected prefixes, user-file order, finite regex states; supporting
  `Proofs/RegexStates.lean`), `SpecShell.lean`/`SpecShellProxy.lean`/`SpecShellConn.lean` (the
  shell's own code over the model `ShellModel.lean`: whole connections, the proxy, file bytes;
  R43–R45), `SpecShellLimit.lean` (the limiter's I/O over the model: waits, places given back,
  the limiter's clock; R67), `SpecCapture.lean` (regex captures `$1`…`$9`: PCRE's first match,
  the thread bound, where captures may be used; R68), `SpecConfigText.lean` (location heads, `root`, `alias`, user file, `-p` prefix; the
  deployed hackme.click configuration; R46), `SpecAccessExact.lean` (exact witnesses for R12, R14,
  R29, R32), `SpecRfc2.lean` (IMF-fixdate grammar, Range units, proxied preconditions; R47), `SpecRfc3.lean`
  (non-interference of fields the server does not read, forwarded conditionals, upstream status
  classes, the TLS records a connection asks for and the close_notify record's round trip; R61–R64), `SpecGrammar.lean`
  (every field line written is an RFC `field-line`, grammar written from the ABNF; R70), `SpecRfc4.lean`
  (weak tags for files changed this second, `Vary` on 206, conditionals only where a representation
  is selected, no 401 without a challenge; R71, R72), `SpecChallenge.lean` (every 401 answer carries
  its challenge over the whole serving loop, R72), `SpecTls.lean` (what LeanTLS's write, read and
  close put on the wire over LeanTLS's model, KeyUpdate included; `TlsContract` proved; the wire of a
  TLS connection, R73), `SpecRfc5.lean` (upstream targets at most `maxTarget`, R74; the upstream
  `Host` a valid authority, R75). A new spec file must be added to `SPEC_MODULES` in `scripts/gen_audit.py`
  (and imported by `Requirements.lean` if a requirement cites it), or the audit skips it.
- `Proofs/CryptVector/` is generated by `scripts/gen_crypt_vector.py` (one `decide +kernel` lemma
  per SHA-256 block and per round of Drepper's `rounds=1000` vector). It is heavy: about 6 min and
  3 GB to build, rebuilt only when `Crypt.lean` or LeanTLS changes. `Main.lean` imports only the
  runtime modules (`Serve`, `Proxy`), never a spec, so `lake build lnginx` builds no proofs.
- `Main.handle` runs `serveRequest` once (`runServe` answers its `stat` questions) and sends the
  `Final` it returns; `connLoop` asks `connStep` (which asks `frame`) what to do with the bytes it
  holds and continues with exactly the `rest` it gets; `relayLoop` sends what `RelaySt.feed` says; the proxy builds its heads with
  `proxyPlan`/`proxyHead`/`clientFields` and never writes a second response once a head was sent.
- Routing is a stat program (`Step`): `route` asks `stat` questions and `Main.runStep` answers
  them. `try_files` serves a hit only if its path selects the current location; otherwise it is an
  internal redirect (`routeAuth_file_authorized`). Keep it that way: serving another location's
  file here skips that location's `auth_basic`.
- The specs model the file system as a function of path bytes. `Main.statPath` keeps that true on
  case-insensitive file systems (exact names below `root`/`alias`); don't bypass it.
- Slow clients: `Watch.limit` is a hard deadline for every read (TLS handshake, request head),
  enforced by the sweeper however many reads LeanTLS makes; `worker_connections` caps connections.
  Writes go through `sendW` (60 s `send_timeout`; the sweeper calls `abortSocket` in
  `c/reuseport.c`). The proxy forwards `percentEncodeStrict np.uri`, never `req.path`. Specs quantify over all answers. New file-system lookups must go through `Step.stat`
  with paths built as `base ++ joinSegs segs` from safe segments, or `route_confined` breaks.
- `parseRequest` is written as explicit matches (no `do`) so proofs can split every branch.
- `Main.serveConn` restricts the configuration to the connection's local address
  (`Config.atLocal`, from `getSockName`) before anything else, so selection by `Host` or SNI
  (`pickIdentity`) never sees servers of other addresses. Keep it first.
- TLS: `Main.tlsLink` is `tlsLinkOf` (`TlsLink.lean`) with the socket's shutdown and the read
  limit; `send`/`close`/`recv` are LeanTLS's `Conn.write`/`Conn.close`/`Conn.read` by `rfl`
  (`tlsLinkOf_send`, `tlsLinkOf_close`), which R73 builds on. Keep the TLS glue there: anything
  added between the link and LeanTLS (buffering, a shutdown before `close`) breaks R73.
- `proxyTo` refuses (414) a forwarded target longer than `maxTarget` (R74), and `setHost` uses a
  `proxy_set_header Host` value only when `hostOk` (R75).
- Every `Location` goes through `redirectLocation` (`redirectTarget`, `dirRedirect`). A new
  redirect source must go through it too, or `answerRequest_locations` (R33) breaks.
- What the shell takes from outside goes through a named pure function (`clientOf`,
  `requestVars`, `userTable`/`usersFor`, `pickIdentityBy`, R42d), and its loops only do the I/O
  that `connStep`, `chunkNext`, `upHeadStep` and `RelaySt.feed` say (R42a–c). A new loop
  decision belongs in such a step function with a spec.

- Read timeouts: `Main.recvW` only records a deadline; the `sweeper` task cancels overdue reads
  once a second (`cancelRecv`). Do not go back to a timer per read or to `Selectable.one`: all
  socket I/O goes through one libuv loop, and every extra loop operation per request costs
  throughput (Selectable: ~4x, timer per read: ~25%, measured).
- `limit_req`/`limit_conn`: routing stops with `Final.limit` when a hop's limits are undecided
  (`gateAt`); `Shell.gated` calls the limiter (`Ops.limit`: `Main.ioOps` applies `limTrans`, i.e.
  `limitDecide` at the clock `max now last`, under the limiter mutex), waits the delay (`pause`),
  reruns with the answer (`Gates.after`) and gives the places back in `withRelease` (also on an
  exception). R67 proves this over the model (`SpecShellLimit.lean`). Keep every limit decision in
  `limitDecide`, and every limiter effect in `gated`: `answerFinal_noLim` needs the answer code to
  stay free of `Ops.limit`/`Ops.sleep`.
- Small files and their gzip encodings are cached in `Env.fileCache`, keyed by path and checked
  against the size and mtime of the router's `stat`; files changed in the last 2 s are not cached.
- Zone tables (`Limit.lean`): lists of 8 states, each with one debt state. A full list evicts its
  last (least recently written) state into the debt (`putEvict`, R69), so R55's per-key bound
  survives eviction. `keySet` keeps its 64-bit constant as the first factor of `*`: the other
  order makes the kernel unfold the literal (a proof that compares two table lookups never ends).
- Optimising LeanTLS crypto: keep the simple function as the spec, add a fast one, prove them
  equal, and register the equality with `@[csimp]` (see `LeanTLS/Poly1305.lean`).
- Replacing an installed binary: `rm` it first, then `cp`. Overwriting in place makes macOS kill
  the new binary (exit 137, stale code signature).

## Specs, not tests
- `LeanNginx/Requirements.lean` is the contract: 73 requirements (R1–R64 and R67–R75, R40 as R40a–R40d and
  R42 as R42a–R42d: 79 theorems; keep the numbers
  stable, strengthen in place, add new ones at the end), each a plain sentence with its source
  (RFC section, nginx docs, CWE) and a Lean statement written out in full (no `Spec.` names in it;
  terms go in the module doc's vocabulary), proved by citing theorems of the `Spec*.lean` files.
  Its module docstring lists what is *outside* the contract; keep that list honest. Requirement docstrings carry the word `primary-spec` when the
  requirement is the main spec of the function it is about (VeriLib/probe-lean reads it): at most
  one per function.
- No runtime unit tests. The `Spec*.lean` files are the test suite; sections name the nginx
  feature and the nginx-tests script it corresponds to.
- New or changed behaviour gets a spec (docstring saying what it guarantees). Then run
  `./audit.sh`: it regenerates `LeanNginx/Audit.lean` (requirements and specs; 1242 theorems as of
  2026-12-12) and fails on any axiom other than `propext`, `Classical.choice`, `Quot.sound`.
- `docs/function-audit.md` records the per-function coverage audit (HAS / TRANSITIVE / WORTH /
  SKIP); update its tables when a function gains or loses a spec.
- Decisions that pick a status, a header, a body length or a path belong in the pure layer with a
  spec (e.g. `simpleWire` decides the bytes of an in-memory response). Anything still decided in
  `Main.lean` is listed under "Outside this contract" in `Requirements.lean`.
- State specs for all inputs where possible. Concrete vectors: `decide +kernel` (or `rfl`);
  never `native_decide`. Write byte literals as `b!"text"`.
- Supporting lemmas go in `LeanNginx/Proofs/` (`Wire.lean`: request-target bytes and upstream targets).
- The VeriLib page source is `pages/leannginx.md` (`OWNER` is replaced by the account name when posting).
- Regex: `Regex.lean` (derivative matcher); `Proofs/Regex.lean` proves `matchB_iff` against the
  inductive `Matches`; `Proofs/Regex{Syntax,Literal,Case,Repeat,Size}.lean` prove the translation
  (anchors with PCRE's `$`, alternation, literals, `~*`, repetition, classes, size cap). New
  syntax must compile to the existing `Re` constructors, or extend `Re` and the proof.
  `Proofs/RegexStates.lean` proves the matcher holds one of `r.derivStates` (R6); it depends on
  `mkAlt` flattening, sorting and de-duplicating alternations, so keep that normal form.
  Captures (`$1`…`$9`, R68): `RegexCap.lean` parses the pattern a second time into `TRe` (groups,
  alternation and greedy/lazy flags; `parseT_erase` proves it erases to the plain parser's `Re`, so
  keep the two parsers in step) and runs a thread machine (`capMatch`, no backtracking) proved equal
  to `pcreFirst`, PCRE's backtracking order (`Proofs/RegexCap{Spec,Parse,Bound}.lean`). `locCaps`
  fills `Vars.caps` per hop; `$n` is read only through `Vars.lookup`; a `proxy_pass` capture
  template is `Upstream.capTail`, expanded inside `route`'s proxy branch (R17/R53 unchanged).
- `elabConfig`'s warnings are `configWarnings ds ++ shadowWarnings`: `nginx -t` warns about a
  regex location that can take URIs from a plain prefix location without its `auth_basic` or
  `allow`/`deny` (R15). Location choice is proved equal to `nginxSelect` (R4); change both or
  neither.
- The audit allows lean-zip's `bv_decide` axioms only for `gzip_roundtrip` (`BV_DECIDE_OK` in
  `scripts/gen_audit.py`).
- `Except` gets `DecidableEq` via `deriving instance` at the top of `Spec.lean`.
- `scripts/smoke.sh` has 280 checks; behaviour fixes get a live check or a `-t` refusal check.
