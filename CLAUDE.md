# leannginx — nginx-compatible web server in Lean 4, with specs

## Workflow
- Lean 4.35.0 (pinned because lean-zip's commit builds with 4.35, not 4.36), no Mathlib. Builds
  locally on macOS: `lake build` checks every proof and spec (the default target is the
  `LeanNginx` library only — probe-lean loads default targets); `lake build lnginx` builds the
  server binary.
- Dependencies: LeanTLS (HTTPS; its server side lives in that repo: `LeanTLS/Server.lean`,
  `ServerMessages.lean`, `Sign.lean`, specs in `LeanTLS/Spec/Server.lean`) and lean-zip (gzip).
  Always `lake update --keep-toolchain`; plain `lake update` bumps to LeanTLS's 4.36 toolchain and
  lean-zip stops building.
- `scripts/smoke.sh` is the end-to-end check of the binary (ports 18089 HTTP, 18091 HTTPS with
  throwaway openssl certificates, python upstream on 18090). Run it after touching `Main.lean`.
- The default site is `conf/nginx.conf` + `html/`; `.lake/build/bin/lnginx` serves it on
  http://127.0.0.1:8080/.

## Architecture
- Pure, specified: `Bytes`, `Uri`, `Http`, `Config`, `Route`, `Response`, `Serve` (the answer
  with internal redirects and `error_page`, request framing, keep-alive, file plans, log lines),
  `Proxy` (upstream request/response heads, chunked decoding) (all on `Bytes := List UInt8`).
  Their specs: `Spec.lean`, `SpecServe.lean`. IO shell: `Main.lean` only (sockets via
  `Std.Async`, files, clock, logs). Keep decisions out of `Main.lean`: anything that decides a
  status code, a header, or a file path belongs in the pure layer with a spec.
- `Main.handle` runs `serveRequest` once (`runServe` answers its `stat` questions) and sends the
  `Final` it returns; `connLoop` asks `frame` where a request ends; the proxy builds its heads with
  `upstreamHead`/`clientFields` and never writes a second response once a head was sent.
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

- Read timeouts: `Main.recvW` only records a deadline; the `sweeper` task cancels overdue reads
  once a second (`cancelRecv`). Do not go back to a timer per read or to `Selectable.one`: all
  socket I/O goes through one libuv loop, and every extra loop operation per request costs
  throughput (Selectable: ~4x, timer per read: ~25%, measured).
- Small files and their gzip encodings are cached in `Env.fileCache`, keyed by path and checked
  against the size and mtime of the router's `stat`; files changed in the last 2 s are not cached.
- Optimising LeanTLS crypto: keep the simple function as the spec, add a fast one, prove them
  equal, and register the equality with `@[csimp]` (see `LeanTLS/Poly1305.lean`).
- Replacing an installed binary: `rm` it first, then `cp`. Overwriting in place makes macOS kill
  the new binary (exit 137, stale code signature).

## Specs, not tests
- `LeanNginx/Requirements.lean` is the contract: a few pages of requirements (R1, R2, …), each a
  plain sentence with its source (RFC section, nginx docs, CWE) and a Lean statement written out
  in full, proved by a `Spec.lean` theorem. Its module docstring lists what is *outside* the
  contract; keep that list honest. Requirement docstrings carry the word `primary-spec` when the
  requirement is the main spec of the function it is about (VeriLib/probe-lean reads it): at most
  one per function.
- No runtime unit tests. `LeanNginx/Spec.lean` is the test suite; sections name the nginx
  feature and the nginx-tests script it corresponds to.
- New or changed behaviour gets a spec (docstring saying what it guarantees). Then run
  `./audit.sh`: it regenerates `LeanNginx/Audit.lean` (requirements and specs) and fails on any
  axiom other than `propext`, `Classical.choice`, `Quot.sound`.
- Decisions that pick a status, a header, a body length or a path belong in the pure layer with a
  spec (e.g. `simpleWire` decides the bytes of an in-memory response). Anything still decided in
  `Main.lean` is listed under "Outside this contract" in `Requirements.lean`.
- State specs for all inputs where possible. Concrete vectors: `decide +kernel` (or `rfl`);
  never `native_decide`. Write byte literals as `b!"text"`.
- Supporting lemmas go in `LeanNginx/Proofs/` (`Wire.lean`: request-target bytes and upstream targets).
- The VeriLib page source is `pages/leannginx.md` (`OWNER` is replaced by the account name when posting).
- Regex: `Regex.lean` (derivative matcher); `Proofs/Regex.lean` proves `matchB_iff` against the
  inductive `Matches`. New syntax must compile to the existing `Re` constructors, or extend `Re`
  and the proof.
- The audit allows lean-zip's `bv_decide` axioms only for `gzip_roundtrip` (`BV_DECIDE_OK` in
  `scripts/gen_audit.py`).
- `Except` gets `DecidableEq` via `deriving instance` at the top of `Spec.lean`.
