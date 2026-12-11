# The IO shell and what reaches it from the proofs

This note records what `Main.lean` (the IO shell) now asks the pure layer for, what is still
trusted, and proposed wording for the public page (`pages/leannginx.md`) and `README.md`. Those two
files are not edited on this branch.

## What `Main.lean` delegates

| Shell code | Pure function (spec) | Requirement |
|---|---|---|
| `connLoop`, `readStep`, `readBody`: where a request starts and ends, when to read more, refuse, answer, keep going | `connStep` (`SpecConn`: `connStep_spec`, `connStep_serve_wire`, `connStep_readBody_append`, `connStep_incremental`, `pipeline_sound`) | R42a |
| `readChunked`: each piece of a chunked request body, and where the next request starts | `chunkNext` (`chunkNext_spec`, `chunkLoop_feed`, `connStep_chunked_wire`) | R42a, R34 |
| Refusals (400/413/414/431/501/505) and closing | `connStep` (`connStep_refuse_closes`, `connStep_bad`, `parseRequest_conflict_400`) | R42a |
| Head and body sizes, deadlines | `maxHead`, `bodyLimit`, `headTimeoutMs`, `clientBodyTimeoutMs`, `sendTimeoutMs`, `upstreamTimeoutMs` (`conn_bounds`) | R42b |
| `readUpHead`: the upstream's response head | `upHeadStep` (`upHeadStep_spec`, `upHeadStep_incremental`) | R42c |
| `relayLoop`: the upstream's body (length, chunked, close) | `RelaySt.feed` (`relay_counted_run`, `relay_chunks_run`, `relay_close_nothing`, `relay_keep_framed`) | R42c |
| Client address for `allow`/`deny` | `clientOf` of `getPeerName` (`clientOf_spec`) | R42d, R39 |
| `$server_name`, `$request_uri`, `$remote_addr` | `requestVars` (`requestVars_spec`, `serveRequest_vars`) | R42d, R25 |
| `auth_basic_user_file` contents per location | `userTable`/`usersFor` (`usersFor_userTable`, `parseUsers_lines`) | R42d, R16 |
| TLS certificate, with fallback | `pickIdentityBy` (`pickIdentityBy_spec`) | R42d, R38 |

The upstream's chunked body is now decoded by the strict decoder of request bodies (`ChunkSt`,
R34), not the lenient `Dechunk`. `Dechunk` is no longer used by the shell.

## Still trusted

- Socket I/O (Std.Async, libuv, `c/reuseport.c`) and that the shell's loops do exactly what the
  step functions return: send what they say, continue with the `rest` they hand back, start
  each request at position 0, stop when the relay state is not `waiting`.
- Enforcing the deadlines: the sweeper cancels overdue reads and aborts overdue writes once a
  second. The values are proved; the enforcement is not.
- That the peer address comes from the accepted socket, that each user file is read whole with
  `readBinFile` under the configured path, and that `env.idents[sv.idx]` is the identity loaded
  for server `sv`.
- Reading files, the small-file cache, directory listings, the TLS handshake (LeanTLS), lean-zip.

## Proposed wording

**Instead of** "Every decision it makes about a request ... is made by pure Lean code that
`lake build` checks against a specification":

> The decisions about a request (whether it is well formed, where it ends and the next one
> starts, which `server` and `location` handle it, which file on disk answers it, and who may
> see it) are made by pure Lean functions with specifications that `lake build` checks. The
> code that moves bytes between those functions and the network and disk is small and
> unverified: socket I/O, timers, reading files, and the TLS handshake library.

**Table rows** (the "In leannginx" column):

| Attack | In leannginx |
|---|---|
| Path traversal | proved: every path the server looks at or serves lies under the selected location's `root` or `alias`, for every request and every state of the disk (R7, R29). Trusted: the shell opens the path it is given. |
| Request smuggling | proved: ambiguous framing (`Content-Length` with `Transfer-Encoding`, two different `Content-Length`s) is refused with 400 and the connection closed, and the requests answered on a connection are, in order, consecutive pieces of the byte stream, each ending where its own framing says (R1, R30, R34, R42a). An upstream that misframes its response cannot desynchronise the client connection (R42c). Trusted: the shell's loop does the I/O the step function says. |
| Header injection | proved: every header the pure layer renders (`renderHead`) has no CR or LF in a name or value (R18), including relayed upstream fields. Trusted: the shell writes only rendered heads. |

**R31** (not changed here; its conjunct about `Dechunk` now describes unused code): either drop
the `Dechunk` conjunct and cite R42c for upstream chunked bodies, or mark `Dechunk` as kept for
reference only.

**CLAUDE.md**: "`connLoop` asks `frame` where a request ends" should read "`connLoop` asks
`connStep` (which asks `frame`)"; "41 requirements" becomes 45 (R42a–R42d); the smoke count
is 217.
