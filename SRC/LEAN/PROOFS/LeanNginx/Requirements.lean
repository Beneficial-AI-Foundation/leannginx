import LeanNginx.SpecConfig
import LeanNginx.SpecCore
import LeanNginx.SpecServe
import LeanNginx.SpecAuthRegex
import LeanNginx.SpecAccess
import LeanNginx.SpecProxy2
import LeanNginx.SpecRfc
import LeanNginx.SpecChunked
import LeanNginx.SpecCond
import LeanNginx.SpecReqLine
import LeanNginx.SpecConn
import LeanNginx.SpecVhost
import LeanNginx.SpecRouting
import LeanNginx.SpecShellConn
import LeanNginx.SpecConfigText
import LeanNginx.SpecAccessExact
import LeanNginx.SpecRfc2
import LeanNginx.SpecFeat
import LeanNginx.SpecRfc3
import LeanNginx.SpecFeat2
import LeanNginx.SpecShellLimit
import LeanNginx.SpecGrammar
import LeanNginx.SpecRfc4
import LeanNginx.SpecCapture
import LeanNginx.SpecTls
import LeanNginx.SpecChallenge
import LeanNginx.SpecRfc5
import LeanNginx.SpecCertAddr
/-!
# leannginx: the requirements

This file is the contract. It is short on purpose: a person should be able to read it in an
afternoon and decide whether these are the right promises for a web server that faces the
internet. Everything else in the repository (about 15,000 lines of implementation and proofs) does
not need that reading, because Lean checks it against the statements below on every build.

How to read a requirement:

* **The sentence** says what the server shall do, in plain words, with its source: an RFC
  section, the nginx documentation, or a known attack class (CWE).
* **The Lean statement** says the same thing exactly. It is written out in full here, in terms of
  the pure functions the server runs (`parseRequest`, `normalizePath`, `selectLocation`, `route`,
  `routeAuth`, `serveRequest`, `frame`, `elabConfig`, `renderHead`, `simpleWire`, …), so it can be
  read without opening the specification.
* **The proof** cites theorems of the specification (`LeanNginx/Spec.lean`, `SpecConfig.lean`,
  `SpecCore.lean`, `SpecServe.lean`, `SpecAuthRegex.lean`, `SpecAccess.lean`, `SpecProxy2.lean`,
  `SpecRfc.lean`, `SpecChunked.lean`, `SpecCond.lean`, `SpecReqLine.lean`, `SpecConn.lean`,
  `SpecVhost.lean`, `SpecRouting.lean`, `SpecShell.lean`, `SpecShellProxy.lean`,
  `SpecShellConn.lean`, `SpecConfigText.lean`, `SpecAccessExact.lean`, `SpecRfc2.lean`, and the
  later `Spec*.lean` files (`SpecTls.lean`, `SpecChallenge.lean`, `SpecRfc5.lean`, …), all in
  namespace `LeanNginx.Spec`, with
  their conformance vectors). If a definition changes so that a requirement no longer holds, the
  build fails here.

Requirements quantify over *every* configuration, request, credential and file-system state
(`o : Bytes → Option Kind` answers each `stat` question; the theorems hold for every answer).
R43–R45 run the shell's own code over a model of the world in which even that is not assumed:
the `stat` answers are a stream, so the same path may get different answers.

Vocabulary used below (all defined in the code):

*Requests and paths.*
`targetByteOk c` – a byte a request target may carry: no control byte, space or DEL.
`requestLineError line` – the status a request line decides on its own, if it is refused;
`earlyReject buf` – that status and the line's position, once the first line has arrived whole.
`knownMethod m` – `m` is one of the nine standard methods (GET … PATCH), in upper case.
`headerVals hs n` – the values of the fields named `n` (lower case), in order.
`singletonFields` – `host`, `authorization`, `if-modified-since`, `if-unmodified-since`,
`if-match`, `if-none-match`, `if-range`, `expect`: fields nginx refuses to see twice.
`headLines`, `splitOnByte`, `parseVersion`, `parseTarget`, `parseField` – the head's lines, a split
at every given byte, `HTTP/1.x`, origin or absolute form, and one `name: value` line.
`splitAuthority rest` – the authority of an absolute-form target (up to the first `/` or `?`) and
what follows it.
`r.originTarget` – nginx's `$request_uri`: the target as sent, without scheme and authority.
`Safe s` – a path segment that is non-empty, not `.`/`..`, without `/` and NUL.
`Under base p` – `p` is `base` followed by `/seg₁/…/segₙ` with every segment `Safe`.
`baseOf l eff` – the directory a location serves from: its `alias`, else its effective `root`.
`FileOf l eff np p` – `p` is the file that path `np` names inside location `l`.
`prog.Confined P` – every path the routing/serving program `prog` `stat`s, serves or lists
satisfies `P`, whatever the file system answers.

*Regexes.* `Matches re s` – the textbook inductive semantics of `Re`. `splitTopAlts p` – `p`'s
top-level `|` alternatives. `startAnchored`/`endAnchored`/`altBody` – an alternative's leading
`^`, trailing unescaped `$`, and what is between them; `parseAlt ci fuel body` parses that body
(`fuel` is the recursion bound `compileAlt` uses). `isRegexMeta c` – one of `\ ^ $ . | ? * + ( ) [
] { }`. `posixSpec name` – the ASCII definition of the POSIX class `[:name:]`.
`r.derivs w` – the matcher's state after reading `w` (the derivative of `r` by `w`);
`r.derivStates` – an explicit finite list of terms computed from `r` alone (`Regex.lean`);
`r.stateBound` – the size of its largest member.

*Locations.* `nginxSelect locs uri` – nginx's location search written from its documentation
(`SpecRouting.lean`): an exact `=` match ends it; else the longest matching prefix
(`rememberedPrefix`, first in text order among the longest) is remembered and used at once if it
is `^~`; else the first regex location in text order that matches; else the remembered prefix.
`regexShadows h sv` – the pairs (plain prefix location `p`, regex location `r`) of server `sv`
where `r` can match a URI under `p` and does not refuse everything `p` refuses (`auth_basic` on
with the same user file when `p` has it on; the same `allow`/`deny` list when `p`'s has a `deny`);
`shadowWarnings h` – one `nginx -t` warning per such pair. `authDenied eff users authz` –
`auth_basic` is on in `eff` and the credentials do not verify against its user file.

*Responses.* `bodyless code` – 1xx, 204 or 304: statuses whose responses never carry content.
`httpDate t` – the IMF-fixdate of `t` seconds since the epoch; `parseHttpDate b` – the instant of
an HTTP-date in any of its three formats (IMF-fixdate, RFC 850, asctime). `lastModified mtime now`
– `min mtime now`, the `Last-Modified` time of a file. `etag size mtime` – nginx's entity tag;
`weakEtag t` – its `W/` form; `fileTag w size mtime` – the tag of a file's 200 (weak when `w`:
the answer is compressed, or `sameSecond mtime now`, the file changed in the current second);
`fileVary gz vary` – its `Vary` field (only when compressed, with `gzip_vary`); `withoutRange req`
– `req` without its `Range` fields (the request whose 200 a 206 stands for). `tagList v` – the comma-separated members of an entity-tag list field;
`etagMatches v t`, `ifMatchHolds v t`, `ifRangeHolds ir t lm now` – `If-None-Match` (weak
comparison, `*`), `If-Match` (strong comparison, `*`), `If-Range` (strong comparison, or the
exact `Last-Modified` date when it is at least a second before the response's `Date` `now`). `preconditions m hs tag lm` – what `If-Match`, `If-Unmodified-Since`, `If-None-Match`,
`If-Modified-Since` decide (`proceed`, `notModified`, `failed`). `rangeFor req size` – the range
of a GET or HEAD (`resolveRange`), `full` for every other method. `fileAnswer req size tag lm now` – the
answer for a file (`whole`, `part a b`, `unsat`, `notModified`, `failed`); `rfcFileAnswer` – the
same question answered by RFC 9110 §13.2.2's steps, written out one by one in `SpecCond.lean`.
`condFinal h req f` – the preconditions of a `return` text or listing answered 200, as
`condOutcome req` says: `proceed` for a method that selects no representation (`noSelection`:
CONNECT, OPTIONS, TRACE), else `preconditions` without validators.
`aeItems hs`/`aeRefused ps` – the `Accept-Encoding` codings with their parameters, and whether
the parameters say `q=0`. `wildScore h s` – the length of `s`'s longest wildcard name matching `h`.
`isWS c` – a space or tab. `joinWith [44] es` – the list value `e₁,e₂,…,eₙ` (comma-separated).
`qsBody b` – `b` is a valid inside of an RFC 9110 quoted-string (`qdtext` and quoted-pairs only);
`qsUnescape b` – what a recipient reads from it. `realmQuoted r` – the `auth_basic` realm as sent
between the quotes of the challenge. `addHeaderCodes` – the statuses `add_header` applies to.

*Virtual hosts and redirects.* `serversOn servers port` – the servers with a `listen` on `port`.
`listenAddr l` – the address a `listen` names (`none`: every address, as `*`, `0.0.0.0`, `[::]`
or a bare port; an IPv4-mapped IPv6 address read as IPv4). `la.unmapped` – the local address
`la` of a connection (what `getsockname` reports; `unknown` if it could not be read), an
IPv4-mapped IPv6 one read as IPv4. `l.onAddr la port`/`l.onAny port` – `l` names `la` on `port`,
or every address on `port`. `localServers servers la port` – the servers a connection to `la` on
`port` can reach, each with only its `listen`s there: those that name `la`, else those on every
address (nginx's per-address server lists); the shell answers every connection with
`cfg.atLocal la port`, whose servers are these. `serverNameRedirect sv` – a redirect `return`
text of server `sv` or one of its locations that uses `$server_name`; `sv.primaryName` – its
first name. `locByteOk c` – a byte a URL keeps (not a control byte, space or DEL);
`isSlashB c` – `/` or `\` (browsers read both as `/`); `authEndB c` – `/`, `\`, `?` or `#`, which
end a URL's authority. `splitScheme b` – `b` as `scheme ":" rest` (RFC 3986 scheme), if it has
one. `redirectLocation abs e` – the `Location` made from an expanded text `e`: bytes a URL drops
removed, leading `/` and `\` collapsed into one `/`, and a scheme kept only when `abs` and a
host follows (`hasAuthority`: not `/ \ ? #`, `:` or `@`; else the value becomes a path on this
server); `schemePrefix t` – the text `t` as `scheme://` (written, or `$scheme://`) and the rest;
`leadingVar b` – a variable reference at the start of `b`; `authText b` – the authority text at
the start of `b` (a leading variable, then bytes up to `/ \ ? #` or `$`, then `$server_port` when
a `:` ends what follows a leading variable) and what follows;
`authBad c` – `/ \ ? #` or `@`; `authEncode b` – `b` with `authBad` bytes percent-encoded;
`pathStart e` – `e` with a `/` in front unless it is empty or starts with `/ \ ? #`;
`schemeOf v` – `https` for `v.scheme = https`, else `http`; `redirectTarget v t` – a `return`
text `t` expanded with `v` through `redirectLocation`: for a text with `schemePrefix`, scheme,
`authEncode`d authority and `pathStart`ed rest put together, else the expanded text with
`abs = false`; `redirectTextError t` – `nginx -t`'s objection to a redirect text, if any;
`dirRedirect np q` – the directory redirect (path plus `/`, percent-encoded, plus the query)
through `redirectLocation false`.

*Configuration.* `httpDirs`, `serverDirs b`, `locDirs b` – the `http`, `server`, `location`
directives of a block, in text order. `authOf b` – the `auth_basic` value written in block `b`
(`none` if it has none). `Forall2 R xs ys` – equal lengths, `R` relates the elements position by
position. `Accepted ctx d` – directive `d` may stand in a block of kind `ctx`: it is not refused
for security, its arguments pass `argsError` (variables only where they are expanded and only
known ones, an absolute `index` name only last, a safe host in a redirect), and it is either implemented and
allowed there, or a listed no-effect knob without a block. `securityNames`, `securityRejected` – access-control and header-rewriting directives of
stock nginx that are not implemented (`satisfy`, `limit_except`, `if`, `rewrite`,
`set_real_ip_from`, `proxy_hide_header`, `ssl_verify_client`, …). `framingHeaders` –
`content-length`, `transfer-encoding`, `connection`. `locKey l` – the key under which nginx calls
two locations duplicates (`=` URIs, prefix/`^~` URIs; regexes have none). `escQ w` – `w` with a
backslash before every `"` and `\`.

*Client addresses (`allow`/`deny`).* `ClientAddr` – the TCP peer the shell hands in (`v.client`
of the request's `Vars`): an IPv4 address as a 32-bit number, IPv6 as a 128-bit one, or
`unknown`. `AccessRule` – one `allow` (`allow = true`) or `deny` with its `AccessAddr`: `all`,
`unix:`, or a network `v4 net len`/`v6 net len`. `cidrMatch w net len a` – nginx's test
`(a & mask) == (net & mask)` with the mask of a `len`-bit prefix of a `w`-bit address.
`r.addr.matches c` – rule `r`'s address matches client `c` (by family). `accessView rules c` –
the client as the rules see it (an IPv4-mapped IPv6 address as IPv4 when the list has IPv4 rules
or `all`). `accessDenied eff c` – the effective list `eff.access` refuses `c`.
`parseAccessAddr b` – an `allow`/`deny` argument as a rule address (and whether host bits were
cleared).

*Serving and the proxy.* `serveRequest h port req vars users` – the whole answer to a request,
following internal redirects and `error_page` for at most `maxHops` hops; its `.run o` is the
`Final` answer the shell sends. `Final.source` – the routing action (file, listing, proxy) a final
answer hands out. `answerRequest h port tls sni req vars users` – what the shell runs: 421 when
`misdirected`, else `serveRequest` with `condFinal` on its answer (`tls`: the connection is TLS,
`sni`: the name its handshake asked for). `certServer servers port sni` – the server whose
certificate the handshake sent (the SNI name's, or the port's default without SNI). `tooLargeCode buf` – 414 or 431 for a head over `maxHead`;
`skipNL buf 0` – where the request line starts. `closesStream` – statuses after which the connection is closed. `NoEndBefore
buf k` – no request head ends in `buf` before position `k`. `wireName n` – a field name as
rendered, lower-cased. `hopByHop`, `hiddenUpstream` – fields never forwarded to the upstream,
never relayed from it. `upstreamLine m t` – `m SP t SP HTTP/1.1 CRLF`; `proxyHead m t fs` – the
request head the shell sends upstream: that line, one line per field of `fs`, the empty line.
`connTokens hs` – the field names listed in `Connection`. `UpFrame` – how
an upstream body ends (`none`, `length n`, `chunked`, `close`). `GoodChunk ch` – a chunk with a
non-empty hex size of at most 16 digits equal to its (non-empty) data's length.

*Chunked request bodies.* `r.chunked` – the request's body is framed by `Transfer-Encoding:
chunked`. `teCodings hs` – the transfer codings the request lists (all `Transfer-Encoding` fields
split at commas, trimmed, lower-cased, empty elements dropped). `bodyFraming minor hs` – which
framing a head asks for (`.ok false`: `Content-Length`; `.ok true`: chunked) or the status that
refuses it. `chunkFeed limit st total piece` – one piece of a chunked body fed to the decoder in
state `st` (`ChunkSt.start` at first) with `total` bytes decoded before, under the body limit: a
`BodyStep` (`more st' total'`, `done used` – the body ends `used` bytes into the piece –, `bad`,
`tooBig`) and the data bytes decoded. `st.pending` – the declared size of the chunk being read
that is not decoded yet. `v.after k` – the verdict `v` for a piece that follows `k` bytes (an
end `used` bytes in becomes `k + used`). `Chunk` – a chunk as sent (`size` digits, `ext`
extension, `data`). `chunkedWire cs zeros lastExt tr` – the bytes of a chunked body: each chunk
as size, extension, CRLF, data, CRLF; the last chunk; trailer lines `name:value` CRLF; the final
CRLF. `chunkedOk cs zeros lastExt tr` – it is well-formed: sizes of 1–16 hex digits equal to the
non-empty data's length, a last chunk of 1–16 zeros, extensions `*(BWS ";" BWS token [BWS "=" BWS
(token / quoted-string)])` of at most 4096 bytes, trailer fields with token names and field-byte
values of at most 32768 bytes in all.

*The shell's loops and inputs.* `connStep buf k mb` – what the connection loop does next with the
bytes `buf` read so far (`readHead`, `readBody req need` – read until the buffer holds `need`
bytes –, `serve req line body rest`, `chunked req line piece`, `refuse code …`); `chunkNext` – one
piece of a chunked body for the loop (`more`, `done rest`, `refuse code`). `RequestWire r body w`
– `w` is one request on the wire: empty-line bytes, a head that parses to `r`, its empty line,
and either exactly `Content-Length` bytes that are `body` or a well-formed chunked encoding whose
data is `body`. `pipeline mb n buf` – the requests `connStep` answers in turn from `buf` (at most
`n`), and the bytes left; `PipelineWire rs s rest` – `s` is the wires of `rs`, in order, then
`rest`. `chunkLoop limit st total ps` – `Main.readChunked` over the pieces `ps`. `firstLine` – the
request line logged. `upHeadStep buf k` – the upstream response head read so far (`head h rest`,
`more k'`, `tooLarge`). `RelaySt` – the relay of an upstream body (`counted n`, `chunks st`,
`toClose`, `finished`, `broken`); `RelaySt.start (relayMode head fr)` its start for a response
framed by `fr`; `RelaySt.run st ps` – the state after relaying the pieces `ps` and the bytes sent
to the client. `headTimeoutMs`, `clientBodyTimeoutMs`, `sendTimeoutMs`, `upstreamTimeoutMs` – the
deadlines. `clientOf a` – the client address of socket address `a`; `requestVars` – the
request's variables; `userTable files`/`usersFor` – the user files read, by path;
`pickIdentityBy ident servers port sni` – the TLS identity `certServer` chooses on `port`.
`pickIdentityAt ident servers la port sni` – the TLS identity a handshake on a connection to local
address `la` and `port` uses: `pickIdentityBy` among `localServers servers la port`, each server's
identity by its index (`ident sv.idx`).
`dropFragment t` – `t` up to its first `#`. `rangeOfParts size ps` – the answer to the
satisfiable ranges `ps` (none: `unsat`, one: `part`, more: `multi ps` unless longer than the file
or 1 MiB together, then `full`); `ByteSpec.sel size` – the bytes one range element selects.
`multipartAnswer seed mime size ps datas` – the boundary number, head fields and body of a
`multipart/byteranges` answer; `encapsulated mime size a b data` – one part's fields, empty line
and bytes; `boundaryOf k`, `dashB b` – the boundary and `--` boundary; `occursIn x y` – `x` is a
contiguous piece of `y`. `chunkWire d`, `lastChunk` – one chunk of `d` and the last chunk;
`RelaySt.feedChunked`/`eofChunked` – the relay re-chunking for an HTTP/1.1 client. `parseHttpDate`,
`rfc850Year`, `tagList` – the three date forms, the two-digit-year window, an entity-tag list.
`pageReason`, `hasPage`, `errorBody`, `ctypeField` – nginx's page titles, which statuses have a
page, the page and its type, the `Content-Type` field when there is one. `proxyPathOk p` – no
segment of `p`, raw or decoded, is `.`/`..`-like; `proxyTo up p q` – the forward, or 400.
`authRun users u` – the salt, rounds and expected encoding of one check (one run); `checkRun users u p`
– that run padded to a fixed work count, with its result and cost (`AuthCost`).
`ignoredDirectives`, `ignoredWarning n` – directives accepted without effect and their warning.
`Unsupported c` – directive `c` is a `server_name` with an argument starting with `~` (a regex
name) or an `error_page` with a code written `=code`. `absIndex`'s answer: an absolute `index` name
`i` is an internal redirect to `normalizeDecoded i` (a 500 if it does not normalise).

*Limits (`limit_req`, `limit_conn`).* `ReqZone`/`ConnZone` – a zone (name, `sets` lists, and for
`limit_req` the `rate` in milli-requests per second: `Nr/s` is `N·1000`); `Table α` – a zone's
lists of at most `zoneWays` (8) (key, state) pairs, each with one debt; `t.lookup seed k`,
`t.bucket seed k`, `t.floor seed k` – key `k`'s state, list and its list's debt (the largest
level a state the list evicted would have now); `t.eff seed k` – the state a request of `k`
starts from (its own, else the debt); `t.put seed drop k v` – the list with `(k, v)` placed
first, `none` when the list is full of states `drop` keeps; `drained rate now n` – what is left
of state `n`'s level at `now`; `reqStale rate now n` – state `n` leaked to below a fresh key's; `ReqNode` – a key's `(excess, last)` (milli-requests, ms); `reqTry rate seed
t k now burst` – one zone's decision (`some (level, table)` let through, `none` refused);
`limitDelayMs rate e d` – the delay of a request let through at level `e` (`none` = `nodelay`);
`connAcquire`, `connCount seed t k` – take a place, the places key `k` holds. `Limiter` – all
zones' tables; `Limiter.init seed rz cz` – empty tables. `LimEvent` – one call the shell makes:
`ask k now a rg cg` (`limitDecide`: decide the request's limit lines `a` at `now`) or `free k now
held` (`connFree`: the request finished); `limAfter rz cz lim evs` – the limiter after the calls
`evs`; `reqPassed rz cz z k t0 t1 lim evs` – the requests of `k` that zone `z` let through at
times in `[t0, t1]`; `connHeld rz cz z k lim evs 0` – the places of `k` in `z` taken and not freed;
`ZonesOk rz cz lim` – every table has its configured number of lists and none is longer than
`zoneWays`. `Gates` – what was decided for a request (`pending`/`passed`/`refused code`, and at
which hop); `gateAt g a n` – what hop `n` does: `ask` the limiter, `refuse code` or `go`;
`ServeCtx.gate`, `ServeCtx.limits`, `ServeCtx.hopAt` – the same for a hop of `serveLoop`, the limit
lines of its location, and the hop with its gate. `Final.limit a n` – the loop stops to ask the
limiter.
`checkRun users u p` – the password check's result and its cost (`AuthCost`: SHA-256
compressions, entries visited, bytes compared); `basicOkCost users authz` – the cost of a
request's check; `uniformPasswordLen` (64), `maxPasswordLen` (511); `workBound`, `fileRounds` – the
fixed compression count and the user file's largest `rounds`; `ctEq a b` – the comparison of the
encodings.

*The shell over a model of the world (R43–R45; `ShellModel.lean`, `SpecShell*.lean`).* The shell's
code (`Shell.serveConn`, `Shell.proxyRequest`, `Shell.proxyOn`, `Shell.sendFileRange`, …) is
generic over a monad with effects `Ops` and connections `Link`; `Main` runs it in `IO`, the specs
run it in the model `M`. `World` – the model's state: what each client and upstream read returns
(`Rx`: data, end, timeout, error), which connects and writes fail, the handshake's outcome and
SNI, the clocks, the `stat` answers (a stream), and the trace of events `tr`. `Snap` – the bytes
of each file and the entries of each directory (`S.files path`). `mops S` – the model's effects;
`mLink ch sc sni` – the model connection on channel `ch` (`Chan`: `client`, `tls`, `up i`, the
`i`-th upstream connection); `clientLink` – the client's plain connection; `mAccept` – the TLS
handshake as the world says it ends. `run x w` – result and world after running `x` in `w`.
`Sat x Q` – for every world `w` whose `Date` cache is consistent (`Inv w`), running `x` appends
events `es` to the trace and `Q result es` holds. `Ev` – an event: `recv ch rx`, `send ch b`,
`close ch`, `connect up i`, `connectFail up`. `txData ch es`, `rxData ch es` – the bytes written
to, and the data read from, `ch` in `es`. `ConnTrace cx ch sc sni pend es` – what a connection
does on `ch` from the held bytes `pend` (`SpecShellConn.lean`): `Exchange`s (data reads, at most
one `100 Continue` for a request that asked, data reads, the answer, `Handled`), each continuing
only after a `keep-alive` head, ending in reads that stop (`ReadsEnd`, with `ContinueOK`), a
refusal page with `Connection: close`, or a last exchange, then exactly one close; the reads
before the `100 Continue` (or before the answer, the refusal or the close) were all made while
the head was still incomplete (`HeadReads`: before each of them `connStep` said `readHead`).
`Exchange cx ch sc sni pend pend' keep E` – one such exchange, from the held bytes `pend` to
`pend'`. `continueEv ch` – the write of `100 Continue` on `ch`. `tlsPlan es` – the TLS records
the events of the TLS channel in `es` ask for, in order: `(23, b)` (application data) for a
write of non-empty bytes `b`, `(21, closeNotify)` for the close; `closeNotify` – the
`close_notify` alert body `[1, 0]`. `Handled` – an
`Answered` response (`NoIn`: nothing read or closed meanwhile; `Interims`: 1xx only for HTTP/1.1;
a final head with `HeadOk`: `Date`, `Server`, `connHeader hk` with `hk` only when keep-alive is on
and the request allows it; the connection kept only after `hk`), the upstream side in `UpShape`
(nothing, a failed attempt, or one connection with one request written, reads, the close), and
the response `answerRequest` decided for some answers to its file questions (`Yields`): an
in-memory answer is exactly `simpleWire` of it. `PlainOnTls cx b` – `b` is nginx's 400 page for
plain HTTP on a TLS port. `Clean ch es` – no close of `ch` in `es`, and every read of `ch` in it
returned data. `ProxyTrace`, `ProxyOnTrace` – what a proxied request does (one attempt, the
request bytes `reqBytes method target fields body` = `proxyHead` then the body, written once,
first; the upstream closed last; the client's bytes: interim heads, then a 502/504 page or a
`relayFields` head of a final `upstreamVerdict` followed by `relayRunE` of the bytes read; the
connection kept only when that relay ended complete). `relayRunE chunked st ps eof` – the relay
over the pieces `ps` while it is `waiting`, then (if `eof`) the upstream's close (`RelaySt.close`):
the final state and the bytes the client gets, each piece as `RelaySt.feed` says
(`relayPieceWire`; re-chunked with `RelaySt.feedChunked` when `chunked`, then `eofChunked`'s last
chunk at the close); without re-chunking and without a close it is `RelaySt.run`
(`relayRunW_plain`). `eofIn ch es` – a read of `ch` in `es` returned the peer's close. `noRange req`
– `req` without its `Range` fields.

*Configuration text (R46).* `argOf n b` – the first argument of the first `n` directive of block
`b`. `LocHeadText args kind uri` – a `location` head as documented: `[u]` prefix (no `@`),
`[=, u]` exact, `[^~, u]` stop-regex prefix, `[~, u]`/`[~*, u]` regex compiled by `compileRegex`.
`resolveIn dir p` – `p` if it starts with `/`, else `dir/p`. `absolutize pfx cfg` – the
configuration with every `root`/`alias` resolved against the prefix (and `root html` at `http`
level when none is written): what the server runs. `hackmeConf` – the deployed hackme.click
configuration text (`__HOST__` = `hackme.click`, TLS lines on, `include mime.types` left out);
`serverView pfx cfg` – per server: names, ports with TLS, server `return`, and per location:
modifier (`""` prefix, `=`, `^~`, `~`), URI, effective `auth_basic`, user file, `root`, `alias`.

*Directories (R58).* `statFile k`, `statDir k` – `stat` reported a regular file, a directory.

*The limiter's I/O (R67).* `LimIO` – what the shell did with the limiter in a model run: a call
with its reply, or a wait (`World.lio` records them). `LimLog k L` – the records of one request of
client `k`: nothing, or an `ask` with its reply `r`, then `pauseLog r.delay` (one wait of exactly
`r.delay` ms, none when it is 0), then the records of the rest of the request (again a `LimLog`),
then `FreeLog k r.took F` (none when the reply took no `limit_conn` places, else exactly one `free`
of exactly those places). `limTrans rz cz c s` – one call applied to the limiter's state (zones,
last time): an `ask` at time `max now last`. `limTransRun rz cz s cs` – the state after the calls
`cs` and the `LimEvent`s they are (with the limiter's times).

*Regex captures (R68).* `compileCap ci p` – the location pattern `p` compiled a second time with
its capture groups and the priority of every choice (alternation left first; greedy loops more
first, lazy ones fewer first) into a `CapProg` `P`. `capMatch P w` – the capture machine's answer
on `w`: the spans (start, end) of group 0 (the match) and groups 1, 2, … (`none`: unset), or
`none` for no match. `pcreFirst P w` – PCRE's first match, written from PCRE's documented search:
start positions left to right, top-level alternatives in order (a `^` one only at the start),
then the ways the pattern matches in backtracking order (`TRe.parses`; an iteration that matched
the empty string ends its loop, as in PCRE2), kept when the end anchor (`$`, also before a final
newline) holds. `capState P u` – the machine's threads after reading `u`; `vmRun ts i v` – the
machine run from threads `ts` at position `i` over `v`; `leafConts P.prog []` – the finite list of
thread keys of `P`. `capTexts w c` – the captured texts (an unset group is empty).
`locUsesCaps l` – `l`'s `return`, `try_files` or `proxy_pass` uses `$1` … `$9`; `capProgOf l` – the
capture program of regex location `l`; `locCaps l uri` – the captures `$1` … `$9` of the hop
(`Vars.caps`). `isCapName n` – `n` is one digit `1`…`9`. `x <:+: y` – `x` is a contiguous piece
of `y`.
*Field grammar (R70).* Written from the RFC's ABNF in `SpecGrammar.lean`: `TCharRfc c` – RFC 9110
§5.6.2 `tchar`; `TokenRfc b` – one or more `tchar`; `FieldVCharRfc c` – `VCHAR` or `obs-text`;
`FieldValueRfc v` – `field-vchar`, SP and HTAB, not starting or ending with SP or HTAB (RFC 9110
§5.5 `*field-content`); `FieldLineRfc l` – `l` is `name ": " value CRLF` with a `TokenRfc` name
and a `FieldValueRfc` value (RFC 9112 §5 `field-line` with one SP of OWS). `cleanName n`,
`cleanValue v` – a name and a value as `renderField` writes them; `parseField l` – the server's
parser of one field line (lower-cased name, trimmed value).

*Status sources (R72).* `parseReturn args` – a `return`'s code and text or URL; `tryFilesCode c`
– the status of `try_files … =c`; `limitStatusArg d` – the code of `limit_req_status` or
`limit_conn_status`. `RetFree sv` – no `return` of server `sv` or of its locations is 401.
`f.Challenged` – if the final answer `f` has status 401 (an in-memory answer, a listing, or an
`error_page` file answering a 401) its fields include `WWW-Authenticate: Basic realm="…"`
(`HasChallenge`). `g.req`, `g.conn` – the limiter's decisions for the request (`Gate`:
`pending`, `passed`, `refused code`).

*TLS (R73), over LeanTLS's model (`LeanTLS.Model`, RFC 9846).* A LeanTLS `World` holds the bytes
sent (`out`, a list of writes; `flat` joins them) and the connection state `st`: `failed`, the
sending direction `wr` (`dirAt sec kl n`: the traffic keys of secret `sec` with AEAD key length
`kl`, at sequence number `n`) and `kuSent`, the KeyUpdates sent. `LeanTLS.Model.run p w` runs the
engine program `p` (`writeOp`, `readOp`, `closeOp`: `Conn.write`, `Conn.read`, `Conn.close`) in
`w`; it is the interpreter the shell uses with pure effects (LeanTLS's `run_eq_interp`).
`keyRecordLimit` (2^24 records per key) and `maxKeyUpdates` (2^48 − 4) are LeanTLS's limits.
`WRec` – a protected record: secret `sec`, sequence number `seq`, content type `ty`, content `c`;
`r.bytes kl` – its bytes on the wire (`sealRecord` under the secret's traffic keys);
`wireOf kl rs` – the bytes of records `rs`, in order; `appData rs` – the contents of the records
of type 23, concatenated; `IsKU r` – `r` is a KeyUpdate message (type 22, `update_not_requested`).
`linkProg wait k es` – what the TLS link (`tlsLinkOf`, the shell's link on `ssl` ports) does for
a connection's events `es`: `writeOp b` for a send of `b` on the TLS channel, `readOp` (with the
`k`-th read's wait `wait k`) for a read, `closeOp` for its close; other channels' events do not
touch it. `LeanTLS.alertBody 0` – the close_notify alert.

*Dates (R47).* `ImfFixdate b` – RFC 9110 §5.6.7's IMF-fixdate grammar, written out from the RFC.

## Outside this contract

What these requirements do **not** cover, so that nobody reads more into them than is there:

1. **The IO shell (`Main.lean`).** The connection loop, request reading, answering, files, the
   proxy and the relay are `Shell.lean`, generic over the effects, and R43–R45 prove what that
   code does over a model of the effects. What is trusted is that `Main`'s effects (`ioOps`, the
   plain and TLS links) behave as the model's: `recv` returns the next bytes, a timeout, the
   peer's close or an error; `send` writes the bytes or fails; `close` closes (on TLS, what
   LeanTLS's `Conn.write`, `Conn.read` and `Conn.close` put on the wire is proved over LeanTLS's
   own model, R73; trusted there: that LeanTLS's socket effects, `transportEffects`, deliver the
   bytes in order and keep the connection state, which is its `Spec/IOModel.lean`'s own trusted
   base); `stat`
   (`statPath`), `openFile`/`read`, `readWhole`, `gzipFile`, `listDir` answer from the file
   system; `monoMs`/`nowSecs` are clocks; `connect` resolves and connects; and the sweeper turns
   overdue reads and writes into timeouts and failures. The rest of this item lists what the
   shell decides itself. The loop over internal redirects and `error_page` (R29), request framing and
   keep-alive (R30), where each request on a connection starts and ends (`connStep`,
   `chunkNext`; R42a), the loop's bounds and deadlines (R42b), the proxy's heads (R31) and the
   relay of its body (`upHeadStep`, `RelaySt.feed`; R42c), error answers and log lines (R32),
   redirects (R33), the client address, the request's variables, the user files and the TLS
   identity (`clientOf`, `requestVars`, `usersFor`, `pickIdentityBy`, `pickIdentityAt`; R42d, R76)
   are decided there.
   Left to `Main` and trusted: socket I/O itself (the loops `connLoop`, `readStep`, `readBody`,
   `readChunked`, `relayLoop`, the re-chunking relay, `sendFileRange`, `readFileRange` and the
   multipart answer `sendMultipart` are `Shell.lean` and proved over the model, R43–R45); enforcing
   the deadlines (the sweeper cancels overdue reads and aborts overdue writes once a second; proxy
   connect timeout); the file handle's reads (a range is reached by reading and discarding,
   since Lean's file handles have no seek; R44 proves the bytes over the model's file), the boundary counter's
   storage (`Env.boundarySeq`; the model lets it be any number, and `multipartAnswer` proves the
   boundary chosen occurs in no part whatever the seed), the small-file
   cache, reading a directory for a listing (`listDir`), the TLS handshake (LeanTLS), worker
   processes, reading the connection's local address from the accepted socket (`getsockname`;
   the servers it selects are `Config.atLocal`'s, R24), and taking the peer address from the
   accepted socket (R39: behind a load balancer that is the balancer, since
   `set_real_ip_from`/`real_ip_header` are refused). Also decided there and trusted: the
   `-p` prefix string (`absolutize` itself is pure and proved, R46), opening one listening socket per
   address and port with `ssl` when any of its `listen`s says so (`uniq`; `nginx -t` makes the
   `listen`s of one address and port agree on `ssl`, R38), loading the TLS certificates and
   mapping them to servers (`idents`; startup fails when a server with an `ssl` listen has
   none), the upstream's DNS lookup and address choice (IPv4 first), reading the files an
   `include` names (which names a pattern matches is the pure `includeMatch`, proved to be
   glob(3)'s meaning of `*`: `Spec.globMatch_iff`, `Spec.includeMatch_iff`; patterns with other
   glob syntax and an `include` with a block are refused), and the `worker_connections` cap.
2. **The routing specs model the file system as a function of path bytes** (R43–R45's model
   does not: there every `stat` answer is a fresh one, and file contents are a snapshot `Snap`
   fixed for the connection). Symlinks inside a served
   directory are followed; a file can change between the `stat` and the read. On a
   case-insensitive file system the shell enforces exact names below configured `root`/`alias`
   directories only, not below
   the implicit default root `html` (`statPath`, `exactNames`; which directories are
   case-insensitive is a heuristic, `caselessDir`).
3. **Header values from outside the pure layer:** only the `Date` value (the shell's clock) and
   the values of relayed upstream fields. A proxied response carries the upstream's fields except
   hop-by-hop, framing and hidden ones (R31); their values are only cleaned by `renderHead` (R18),
   not checked against their meaning. `proxy_set_header` values are the configuration's text
   with the request's variables expanded (R36); the `Via` pseudonym is drawn at random by the
   shell (R35).
4. **Not implemented, and not claimed:** preconditions on answers other than files, `return`
   texts and listings answered 200 (proxied answers are forwarded unevaluated, as RFC 9110 §13.2.1
   asks of a server that is not the origin); trailing
   wildcard and regex server names (refused by `nginx -t`; for regex names proved, R59); `listen` with a host
   name (refused by `nginx -t`: only IP addresses, `*` and `localhost`); a server with both
   `.example.com` and `*.example.com` (nginx warns of a conflict and keeps the first; here the
   longer `*.example.com` takes the subdomains); regex captures; request transfer codings other than `chunked` (501;
   R34). `client_max_body_size` is enforced only in `http`;
   inside `server`/`location` it is refused by `nginx -t` rather than ignored. An `error_page`
   hop is a GET (HEAD stays HEAD), so a proxied error page is fetched with GET and without the
   request body. `limit_req`/`limit_conn` (R55–R57) need a single worker (`nginx -t` refuses a
   zone with `worker_processes` other than 1) and key only on `$binary_remote_addr`. A full
   `limit_req` list evicts its least recently written state as nginx evicts the least recently
   used one (R69), but per list of 8 (nginx: per zone), and the evicted bucket is kept as the
   list's debt, which a new key in that list starts from (nginx starts it empty); a full
   `limit_conn` list refuses, as nginx does. The shell's limiter I/O (asking, waiting the delay, giving places back on
   every exit path) is proved over the model (R67); trusted: that `Main.ioOps.limit` applies
   `limTrans` under the mutex (one call at a time) and that `sleep` waits. Regex captures (`$1`…`$9`)
   are implemented in `return`, `try_files` and `proxy_pass` (R68); `proxy_pass` with captures
   still appends the request's query (nginx does not) and percent-encodes the captures (nginx
   sends them decoded), and captures elsewhere (`alias`, `proxy_set_header`, named groups, `${1}`)
   are refused by `nginx -t`. Directives accepted with a `-t` warning (R54) have no effect: the
   built-in deadlines and LeanTLS's protocol version and cipher suites apply.
5. **Regex.** R6 proves the matcher exact for the compiled regex (`Re`) and proves the
   translation from nginx/PCRE syntax for anchors (with PCRE's `$` before a final newline),
   top-level alternation, literals, case folding, repetition (`*`, `{n}`, `{n,m}`, `{n,}`) and
   classes (`\d \w \s`, POSIX `[:name:]`); groups, other quantifiers and refused escapes are
   pinned by vectors (`vector_regex*`), not by a theorem against a PCRE semantics, and
   unsupported syntax is refused rather than guessed. Every compiled regex has at most 10,000
   nodes, and the matcher only ever holds one of an explicit finite list of states of the
   pattern, so the work per byte is bounded by a constant of the pattern (R6). That constant can
   be exponential in the pattern's size: the proof bounds it, it does not make it small.
6. **Configuration.** R28 proves the closed world: every directive `nginx -t` accepts is
   implemented and allowed where it stands, or a listed no-effect knob, and the access-control
   directives it does not implement are refused. What is not proved is that each accepted
   directive *behaves* as in nginx beyond what the requirements here state (R27 states it for
   `auth_basic`, the location list and quoted strings; R46 for the location heads, `root`,
   `alias`, `auth_basic_user_file` and the `-p` prefix). `include` is expanded by the shell (file
   IO, `*` in the file name as glob(3) expands it, at most 10 levels deep) before elaboration; an
   `include` with a block, or with a pattern it would not expand exactly (`?`, `[`, `\`, or `*`
   in a directory name), is refused rather than read in part. The theorems are about the expanded
   directive tree, so an `include` the shell left in place would be refused.
   `proxy_set_header Host …` replaces the upstream `Host` (R36) only with a valid authority
   (R75); unlike nginx, any other value falls back to the configured upstream's. Every 401 the
   server answers carries its challenge (R72) when the limiter's decisions are not `refused 401`:
   the shell's limiter answers with the location's `limit_req_status`/`limit_conn_status`
   (R55–R60, R67), which `nginx -t` refuses at 401 (R72); that chain is not one theorem.
7. **Trusted base:** the Lean kernel and compiler, the C shim `SRC/NATIVE/reuseport.c` (two functions,
   `lnginx_tcp_bind_reuseport` and `lnginx_tcp_abort`, each with its contract stated there),
   libuv, and the LeanTLS and lean-zip libraries (lean-zip's own C files are linked into the
   gzip path) (their own specs apply; SHA-256 is pinned by the kernel-checked
   FIPS 180-4 vectors `sha_fips_*`; SHA-256-crypt is proved equal to Drepper's algorithm as
   written in `Vocab/Drepper.lean`, R16, so a misreading of Drepper's document shared by both would
   not be caught by R16: Drepper's published vectors check that, by `#guard` on every build and by
   the kernel in the separate library `LeanNginxVectors`).
   The axiom audit (`LeanNginx/Audit.lean`) shows that every theorem rests only on `propext`,
   `Classical.choice` and `Quot.sound` (plus lean-zip's `bv_decide` axioms for R22's round trip).
-/

namespace LeanNginx.Requirements
open LeanNginx LeanNginx.Proofs
-- `securityNames` is defined next to its theorems in `SpecConfig.lean` (see the vocabulary).
open LeanNginx.Spec (securityNames)
-- `rfcFileAnswer` (RFC 9110 §13.2.2 step by step) is defined in `SpecCond.lean` (see the vocabulary).
open LeanNginx.Spec (rfcFileAnswer rfcStep3 rfcStep4 rfcStep5)
-- `nginxSelect` (nginx's location algorithm as documented) is defined in `SpecRouting.lean`.
open LeanNginx.Spec (nginxSelect)
-- The model of the world (`ShellModel.lean`) and the shell vocabulary (`SpecShell*.lean`),
-- the configuration-text vocabulary (`SpecConfigText.lean`) and the IMF-fixdate grammar
-- (`SpecRfc2.lean`); see the vocabulary.
open LeanNginx.Model (Sat World Snap mops clientLink mAccept mLink run Chan Ev Rx)
open LeanNginx.Spec (ConnTrace PlainOnTls Clean txData ProxyTrace ProxyOnTrace reqBytes)
open LeanNginx.Spec (Exchange continueEv rxData tlsPlan closeNotify)
open LeanNginx.Spec (argOf LocHeadText hackmeConf serverView ImfFixdate)
open LeanNginx.Spec (Unsupported)
open LeanNginx.Spec (FieldLineRfc TokenRfc FieldValueRfc TCharRfc FieldVCharRfc)
open LeanNginx.Spec (LimLog FreeLog pauseLog limTransRun)
-- R73's vocabulary is defined next to its theorems in `SpecTls.lean`.
open LeanNginx.Spec (WRec wireOf appData IsKU linkProg)

/-! ## Requests (RFC 9112) -/

/-- **R1. A request is accepted only if it is well-formed and its body boundary is unambiguous.**
The method is a token, the version is HTTP/1.0 (minor 0) or HTTP/1.1–1.9 (minor 1: a higher
minor version is treated as the highest one supported, RFC 9110 §2.5; `parseVersion` exactly,
R41), every field name is a token (stored in
lower case) and every value is made of legal field bytes. The request is exactly what its head
says: the request line split at single spaces (the target without its fragment, `#…`, which
RFC 3986 §3.5 keeps out of requests and nginx drops), then one field per line, in order, nothing
dropped, merged or invented. A request with `Transfer-Encoding` is accepted only if it is
HTTP/1.1, carries no `Content-Length` and lists exactly one coding, `chunked` (its body is then
read as R34 says); every other request with `Transfer-Encoding` is refused. Every
`Content-Length` a request carries states the length the server uses, and without one (and
without chunked) the body is empty, so a front proxy and this server cannot disagree about where
the request ends (request smuggling, CWE-444). `Host`, `Authorization`, the conditional fields and `Expect` occur at most
once (nginx: "client sent duplicate header line"), and an HTTP/1.1 request has exactly one
`Host`.
Source: RFC 9112 §2–§6.3, §3.2; nginx `ngx_http_process_unique_header_line`. primary-spec -/
theorem R1_request_head (head : Bytes) (r : Request) (h : parseRequest head = .ok r) :
    isToken r.method = true ∧ r.minor ≤ 1 ∧
    (∀ f ∈ r.headers, isToken f.1 = true ∧ validValue f.2 = true ∧ lowerB f.1 = f.1) ∧
    (∃ line rest v thost, headLines head = line :: rest ∧
      (∃ t, splitOnByte 32 line = [r.method, t, v] ∧ r.target = dropFragment t) ∧ parseVersion v = .ok r.minor ∧
      parseTarget r.target = .ok (thost, r.path, r.query) ∧ rest.mapM parseField = some r.headers) ∧
    (r.chunked = false → headerVals r.headers b!"transfer-encoding" = []) ∧
    (r.chunked = true → r.minor = 1 ∧ headerVals r.headers b!"content-length" = [] ∧
      teCodings r.headers = [b!"chunked"]) ∧
    (∀ v ∈ headerVals r.headers b!"content-length", parseNat? v = some r.contentLength) ∧
    (headerVals r.headers b!"content-length" = [] → r.contentLength = 0) ∧
    (∀ n ∈ singletonFields, (headerVals r.headers n).length ≤ 1) ∧
    (r.minor = 1 → ∃ hv, headerVals r.headers b!"host" = [hv]) :=
  ⟨Spec.parseRequest_method_token head r h, Spec.parseRequest_minor head r h,
    fun f hf => ⟨(Spec.parseRequest_fields head r h f hf).1, (Spec.parseRequest_fields head r h f hf).2,
      Spec.parseRequest_names_lower head r h f hf⟩,
    Spec.parseRequest_head_lines head r h,
    Spec.parseRequest_no_transfer_encoding head r h,
    fun hc => ⟨(Spec.parseRequest_chunked head r h hc).1, (Spec.parseRequest_chunked head r h hc).2.1,
      (Spec.parseRequest_chunked head r h hc).2.2.1⟩,
    Spec.parseRequest_content_length head r h,
    Spec.parseRequest_no_content_length head r h, Spec.parseRequest_singletons head r h,
    Spec.parseRequest_http11_host head r h⟩

/-- **R2. What a client sends cannot start a new line anywhere.** Header values carry no NUL,
CR or LF; the host carries none of NUL, CR, LF, space, `/`, `"`, `<`; the query is made of
request-target bytes. So a value copied into a response header, a log line, a redirect or an
upstream request cannot inject a header or a request (CWE-113, CWE-93).
Source: RFC 9110 §5.5, RFC 9112 §3.2. -/
theorem R2_request_values_inert (head : Bytes) (r : Request) (h : parseRequest head = .ok r) :
    (∀ f ∈ r.headers, ∀ c ∈ f.2, c ≠ 0 ∧ c ≠ 10 ∧ c ≠ 13) ∧
    (∀ host, r.host = some host →
      ∀ c ∈ host, c ≠ 0 ∧ c ≠ 10 ∧ c ≠ 13 ∧ c ≠ 32 ∧ c ≠ 47 ∧ c ≠ 34 ∧ c ≠ 60) ∧
    (∀ q, r.query = some q → ∀ c ∈ q, targetByteOk c = true) :=
  ⟨Spec.parseRequest_values_no_crlf head r h, Spec.parseRequest_host_safe head r h,
    fun q hq => Spec.parseRequest_query_ok head r q h hq⟩

/-! ## Paths (RFC 3986) -/

/-- **R3. A request path is decoded exactly once, then normalised into safe segments.** The path
is percent-decoded once and never again (RFC 3986 §2.4; decoding twice turned `/%2561dmin` into
`/admin` behind the back of the location that was checked). The result has no empty, `.`, `..`,
slash or NUL segment. Its `$uri` reads back as the same path, and starts with exactly one `/`
(so `$uri` in a `Location` header can never become `//other-host`). Normalisation is faithful:
a path of safe segments, percent-encoded as the server writes it, normalises back to exactly
those segments (so `normalizePath` cannot, say, map everything to `/`).
Source: RFC 3986 §2.4, §5.2.4; nginx `$uri`. primary-spec -/
theorem R3_path_normalisation :
    (∀ (raw : Bytes) (np : NPath), normalizePath raw = some np →
      (∃ d, percentDecode raw = some d ∧ normalizeDecoded d = some np) ∧
      (∀ s ∈ np.segs, Safe s) ∧
      normalizeDecoded np.uri = some np ∧
      (np.uri.head? = some 47 ∧ np.uri.tail.head? ≠ some 47)) ∧
    (∀ segs : List Bytes, (∀ s ∈ segs, Safe s) → segs ≠ [] →
      normalizePath (percentEncode (joinSegs segs)) = some { segs := segs, dir := false }) :=
  ⟨fun raw np h => ⟨Spec.normalizePath_decodes_once raw np h, Spec.normalizePath_segments_safe raw np h,
    Spec.normalizePath_uri_stable raw np h, Spec.normalizePath_uri_rooted raw np h⟩,
   fun segs hs hne => Spec.normalizePath_encode_join segs hs hne⟩

/-! ## Choosing the location (nginx `location`) -/

/-- **R4. The location is chosen exactly as nginx documents it.** For every list of locations and
every URI, the choice *is* `nginxSelect`, nginx's search written step by step from its
documentation: an exact `=` match ends the search; otherwise the longest matching prefix is
remembered, and used at once if it is `^~`; otherwise the first regex location in configuration
order that matches is used, else the remembered prefix. In particular the chosen location is a
configured one and matches the URI; a chosen prefix location has no longer matching prefix; a
chosen regex location is the first matching one; a plain prefix is chosen only when no regex
location matches; a `^~` longest prefix wins whatever regexes match; and some location is chosen
whenever one matches. Which location is chosen decides which `auth_basic`, `allow`/`deny` and
directory apply, so this order is a security property (R15 says what `nginx -t` checks about it).
Source: nginx documentation, `location`. primary-spec -/
theorem R4_location_order (locs : List Location) (uri : Bytes) :
    (∀ l, selectLocation locs uri = some l →
      l ∈ locs ∧ matchesLoc l uri = true ∧
      (isPrefixLoc l = true → ∀ l' ∈ locs, isPrefixLoc l' = true → isPrefixB l'.uri uri = true →
        l'.uri.length ≤ l.uri.length) ∧
      (∀ re, l.kind = .regex re → locs.find? (regexHit uri) = some l) ∧
      (l.kind = .pre → locs.find? (regexHit uri) = none)) ∧
    (∀ p ∈ locs, p.kind = .noRegex → isPrefixB p.uri uri = true →
      (∀ l ∈ locs, ¬ (l.kind = .exact ∧ l.uri = uri)) →
      (∀ l ∈ locs, isPrefixLoc l = true → isPrefixB l.uri uri = true →
        l = p ∨ l.uri.length < p.uri.length) →
      selectLocation locs uri = some p) ∧
    (∀ l ∈ locs, matchesLoc l uri = true → ∃ l', selectLocation locs uri = some l') ∧
    selectLocation locs uri = nginxSelect locs uri :=
  ⟨fun l h => ⟨(Spec.selectLocation_sound locs uri l h).1, (Spec.selectLocation_sound locs uri l h).2,
    Spec.selectLocation_longest locs uri l h, fun re hk => Spec.selectLocation_regex locs uri l re h hk,
    Spec.selectLocation_prefix_no_regex locs uri l h⟩,
   fun p hp hk hm hex hmax => Spec.selectLocation_noRegex_wins locs uri p hex hp hk hm hmax,
   fun l hl hm => Spec.selectLocation_total locs uri l hl hm,
   Spec.selectLocation_eq_nginxSelect locs uri⟩

/-- **R5. An exact location always wins.** If a `location = /uri` equals the URI, an exact
location for that URI is chosen, whatever else is configured (the first step of `nginxSelect`,
R4).
Source: nginx documentation, `location`. -/
theorem R5_exact_location_wins (locs : List Location) (uri : Bytes)
    (he : ∃ l ∈ locs, l.kind = .exact ∧ l.uri = uri) :
    ∃ l, selectLocation locs uri = some l ∧ l.kind = .exact ∧ l.uri = uri :=
  Spec.selectLocation_exact locs uri he

/-- **R6. Location regexes mean what they say.** The matcher is exact: for every compiled regex
and every URI it answers yes exactly when the URI is in the regex's language (the textbook
inductive semantics `Matches`). The translation from nginx's PCRE syntax is exact on what decides
most access rules:
* a pattern matches exactly what one of its top-level `|` alternatives matches;
* an alternative matches `pre ++ mid ++ post` where its body matches `mid`; `^` forces `pre` to be
  empty, `$` forces `post` to be empty *or a single newline* (PCRE's `$`, which nginx uses: so
  `GET /admin%0A` is guarded by `location ~ ^/admin$`, as in nginx);
* a pattern without metacharacters matches exactly the URIs containing it;
* `~*` ignores ASCII case for every pattern;
* `\d`, `\w`, `\s` and POSIX classes `[:name:]` are their ASCII sets, and unknown POSIX names are
  refused;
* every compiled regex has at most `maxReSize` (10,000) nodes;
* no regex makes the matcher's work grow with the input: for every regex the matcher's state
  after any prefix of the URI is one of an explicit finite list computed from the regex alone
  (`r.derivStates`, Brzozowski's theorem for the normal form `mkAlt` builds), so it has at most
  `r.stateBound` nodes and each step builds at most `2 · stateBound²`. The bound depends only on
  the pattern; it can be exponential in the pattern's size (a constant per pattern, not a small
  one).
Source: Brzozowski derivatives; PCRE2 `pcre2pattern`; nginx `location ~`, `~*`. primary-spec -/
theorem R6_regex_exact :
    (∀ (re : Re) (uri : Bytes), regexMatches re uri = true ↔ Matches re uri) ∧
    (∀ ci p r, compileRegex ci p = .ok r → ∀ s,
      Matches r s ↔ ∃ q ∈ splitTopAlts p, ∃ r', compileAlt ci q = .ok r' ∧ Matches r' s) ∧
    (∀ ci pat r, compileAlt ci pat = .ok r →
      ∃ core, parseAlt ci (4 * (altBody pat).length + 4) (altBody pat) = .ok (core, []) ∧
        ∀ s, Matches r s ↔ ∃ pre mid post, s = pre ++ mid ++ post ∧ Matches core mid ∧
          (startAnchored pat = true → pre = []) ∧
          (endAnchored pat = true → post = [] ∨ post = [10])) ∧
    (∀ p, (∀ c ∈ p, isRegexMeta c = false) → ∀ r, compileRegex false p = .ok r →
      ∀ s, Matches r s ↔ ∃ a b, s = a ++ p ++ b) ∧
    (∀ p r, compileRegex true p = .ok r → ∀ s, Matches r s ↔ Matches r (lowerB s)) ∧
    (∀ x : UInt8, CClass.mem ⟨false, digitR⟩ x = isDigit x ∧
      CClass.mem ⟨false, wordR⟩ x = (isDigit x || isAlpha x || x == 95) ∧
      CClass.mem ⟨false, spaceR⟩ x = (x == 32 || (9 ≤ x && x ≤ 13))) ∧
    (∀ name, (name ∈ posixNames →
        ∃ rs, posixClass name = some rs ∧ ∀ x, CClass.mem ⟨false, rs⟩ x = posixSpec name x) ∧
      (name ∉ posixNames → posixClass name = none)) ∧
    (∀ ci p r, compileRegex ci p = .ok r → r.size ≤ maxReSize) ∧
    (∀ (re : Re) (uri : Bytes), regexMatches re uri = (re.derivs uri).nullable) ∧
    (∀ (re : Re) (w : Bytes), re.derivs w ∈ re.derivStates ∧ (re.derivs w).size ≤ re.stateBound ∧
      ∀ x, ((re.derivs w).deriv x).size ≤ 2 * re.stateBound * re.stateBound) :=
  ⟨Spec.regexMatches_iff, fun ci p r h s => Spec.regex_alternation ci p r h s,
    fun ci pat r h => Spec.regex_anchors ci pat r h,
    fun p hp r h s => Spec.regex_literal p hp r h s,
    fun p r h s => Spec.regex_ci_lower p r h s, Spec.regex_escape_classes,
    Spec.regex_posix_classes, fun ci p r h => Spec.regex_size_cap ci p r h,
    fun re uri => (Spec.regex_finite_states re).1 uri,
    fun re w => ⟨(Spec.regex_finite_states re).2.1 w, (Spec.regex_finite_states re).2.2.1 w,
      (Spec.regex_finite_states re).2.2.2 w⟩⟩

/-! ## Serving files (nginx `root`, `alias`, `index`, `autoindex`, `try_files`) -/

/-- **R7. No path traversal.** For every configuration, request and file-system state, every path
the server serves or lists is the chosen location's directory (`alias`, else `root`) followed by
safe segments. This includes nginx's own `alias` off-by-slash traversal
(`location /img { alias /data/img/; }` with `GET /img../secret`). For an alias without a trailing
`/`, nginx lets the rest of the URI continue the alias's last name (`location /img { alias
/data/img; }` serves `/img.bak/secret` from `/data/img.bak/secret`, beside the alias's folder);
leannginx answers such a request 404 (`Spec.route_alias_leaves`), so the directory is the alias
itself in every case (`baseOf`).
Source: CWE-22; nginx `root`, `alias`. primary-spec -/
theorem R7_no_traversal (h : HttpConf) (sv : Server) (req : Request) (v : Vars) (raw : Bytes)
    (np : NPath) (hn : normalizePath raw = some np) (o : Bytes → Option Kind) :
    let l := (selectLocation sv.locations np.uri).getD defaultLocation
    ((route h sv req v np).run o).Touches (Under (baseOf l (effective h sv l))) :=
  Spec.route_serves_under h sv req v raw np hn o

/-- **R8. Files outside the served directory cannot change the answer.** Two file systems that
agree on everything under the location's directory give the same answer, whatever else exists,
changes or is missing on the machine (no existence oracle for files outside the tree).
Source: CWE-200, CWE-22. -/
theorem R8_outside_irrelevant (h : HttpConf) (sv : Server) (req : Request) (v : Vars)
    (raw : Bytes) (np : NPath) (hn : normalizePath raw = some np) (o₁ o₂ : Bytes → Option Kind) :
    let l := (selectLocation sv.locations np.uri).getD defaultLocation
    (∀ path, Under (baseOf l (effective h sv l)) path → o₁ path = o₂ path) →
    (route h sv req v np).run o₁ = (route h sv req v np).run o₂ :=
  Spec.route_outside_irrelevant h sv req v raw np hn o₁ o₂

/-- **R9. With `root`, the file named by the URI is served, and no other.** A GET or HEAD for a
file path in a plain `root` location looks at exactly `root ++ $uri`: it serves that file if it
exists, redirects to `$uri/` if it is a directory, and answers 404 otherwise.
Source: nginx documentation, `root`. -/
theorem R9_root_serves_named_file (h : HttpConf) (sv : Server) (req : Request) (v : Vars)
    (raw : Bytes) (np : NPath) (hn : normalizePath raw = some np) (o : Bytes → Option Kind)
    (l : Location) (hl : (selectLocation sv.locations np.uri).getD defaultLocation = l)
    (hsv : sv.ret = none) (hret : l.ret = none) (hpx : l.proxy = none)
    (htf : l.tryFiles = none) (hal : l.alias = none)
    (hm : req.method = b!"GET" ∨ req.method = b!"HEAD") (hd : np.dir = false) :
    let root := dropTrailingSlash ((effective h sv l).root.getD defaultRoot)
    (route h sv req v np).run o =
      match o (root ++ np.uri) with
      | some (.file size mtime) => .file (root ++ np.uri) size mtime
      | some .dir => .redirect 301 (dirRedirect np req.query)
      | none => .error 404 :=
  Spec.route_serves_root_file h sv req v raw np hn o l hl hsv hret hpx htf hal hm hd

/-- **R10. With `alias`, the location prefix is replaced, and nothing else.** For
`location /p/ { alias /dir/; }`, `location /p { alias /dir/; }` or `location /p { alias /dir; }`,
a GET or HEAD for `/p/x/y` looks at exactly `/dir/x/y`. As in nginx, the path is the alias
followed by the rest of the URI; where nginx would let that rest continue the alias's last name
(`location /p/ { alias /dir; }` with `/p/x/y` → `/dirx/y`, or `location /p { alias /dir; }` with
`/px/y` → `/dirx/y`, beside the alias's folder), leannginx looks at no file and answers 404
(`Spec.route_alias_leaves`), and `nginx -t` warns about such an alias (`aliasWarnings`).
Source: nginx documentation, `alias`. -/
theorem R10_alias_replaces_prefix (h : HttpConf) (sv : Server) (req : Request) (v : Vars)
    (raw : Bytes) (np : NPath) (hn : normalizePath raw = some np) (o : Bytes → Option Kind)
    (l : Location) (hl : (selectLocation sv.locations np.uri).getD defaultLocation = l)
    (hsv : sv.ret = none) (hret : l.ret = none) (hpx : l.proxy = none)
    (htf : l.tryFiles = none) (a : Bytes) (hal : l.alias = some a)
    (hm : req.method = b!"GET" ∨ req.method = b!"HEAD") (hd : np.dir = false)
    (p rest : List Bytes) (hsegs : np.segs = p ++ rest) (hne : rest ≠ [])
    (hpre : l.uri = joinSegs p ∨ (l.uri = joinSegs p ++ [47] ∧ a.getLast? = some 47)) :
    let file := dropTrailingSlash a ++ joinSegs rest
    (route h sv req v np).run o =
      match o file with
      | some (.file size mtime) => .file file size mtime
      | some .dir => .redirect 301 (dirRedirect np req.query)
      | none => .error 404 :=
  Spec.route_serves_alias_file h sv req v raw np hn o l hl hsv hret hpx htf a hal hm hd p rest
    hsegs hne hpre

/-- **R11. No directory listing unless it is switched on.** If the answer is a directory
listing, `autoindex on` is in effect for the location that handled the request.
Source: nginx documentation, `autoindex`; CWE-548. -/
theorem R11_listing_only_if_enabled (h : HttpConf) (sv : Server) (req : Request) (v : Vars)
    (np : NPath) (o : Bytes → Option Kind) (p : Bytes)
    (hr : (route h sv req v np).run o = .autoindex p) :
    let l := (selectLocation sv.locations np.uri).getD defaultLocation
    (effective h sv l).autoindex = some true :=
  Spec.route_lists_only_if_enabled h sv req v np o p hr

/-- **R12. `try_files $uri $uri/ …` serves the file the request names.** In a `root` location
whose `try_files` entries before the fallback are `$uri` or `$uri/`, the only file that can be
served is `root ++ $uri` of the request itself: the URI the location (and its access check) was
chosen on. A file is never served for a directory path.
Source: nginx documentation, `try_files`. -/
theorem R12_try_files_uri (h : HttpConf) (sv : Server) (req : Request) (v : Vars)
    (raw : Bytes) (np : NPath) (hn : normalizePath raw = some np) (hv : v.uri = np.uri)
    (o : Bytes → Option Kind) (l : Location)
    (hl : (selectLocation sv.locations np.uri).getD defaultLocation = l)
    (hal : l.alias = none) (items : List Bytes) (last : Bytes)
    (htf : l.tryFiles = some (items ++ [last]))
    (hitems : ∀ i ∈ items, i = b!"$uri" ∨ i = b!"$uri/")
    (path : Bytes) (size : Nat) (mtime : Int)
    (hr : (route h sv req v np).run o = .file path size mtime) :
    np.dir = false ∧ path = dropTrailingSlash ((effective h sv l).root.getD defaultRoot) ++ np.uri :=
  Spec.tryFiles_uri_serves_request_file h sv req v raw np hn hv o l hl hal items last htf hitems
    path size mtime hr

/-- **R13. Internal redirects stay inside the same guarantees.** When routing ends in an internal
redirect (an index file, a `try_files` fallback), the new path is made of safe segments again,
and routing it (with any method, query and variables) is again confined to the directory of the
location chosen for it. A written redirect target (`try_files` fallback, `error_page`) is not
decoded, and its query is made of request-target bytes.
Source: nginx `index`, `try_files`, `error_page`; RFC 3986 §2.4. -/
theorem R13_internal_redirects (h : HttpConf) (sv : Server) (req req' : Request) (v v' : Vars)
    (raw : Bytes) (np : NPath) (hn : normalizePath raw = some np) (o : Bytes → Option Kind)
    (np' : NPath) (q : Option Bytes) (hr : (route h sv req v np).run o = .internal np' q) :
    (∀ s ∈ np'.segs, Safe s) ∧
    (let l := (selectLocation sv.locations np'.uri).getD defaultLocation
     (route h sv req' v' np').Confined (Under (baseOf l (effective h sv l)))) ∧
    (∀ u np₂ q₂, internalTarget u = some (np₂, some q₂) → ∀ c ∈ q₂, targetByteOk c = true) :=
  ⟨Spec.route_internal_safe h sv req v np (normalizePath_safe raw np hn) o np' q hr,
    Spec.route_confined_after_redirect h sv req req' v v' raw np hn o np' q hr,
    fun u np₂ q₂ ht => Spec.internalTarget_query_ok u np₂ q₂ ht⟩

/-! ## Access control (nginx `auth_basic`, RFC 7617) -/

/-- **R14. A file is served only as a file of the location whose access check passed.** If the
answer is a file, it is the file of a path that selects the *same* location that handled the
request (the location chosen for the URI, R4), and that location's `auth_basic` check passed for
the request's credentials. That path is not a directory path (so `location = /x` and
`$`-anchored regex locations are covered as written), and it is the request's own path or a
`try_files` entry made of safe segments. (Not stated here, only described: a `try_files` entry
whose path selects another location is not served by this one. When that location is protected,
the request is handed to it by an internal redirect without a `stat`; otherwise the entry is
looked up under this location's root, and only when it is found there is the request handed to
that location, whose own rules then decide.) The check that applies is the
*chosen* location's: a regex location chosen for `/vault/x.png` applies its own rules, not those
of `location /vault/` (as in nginx); R15 says when `nginx -t` warns about that.
Source: nginx `auth_basic`; CWE-284, CWE-863. primary-spec -/
theorem R14_file_authorized (h : HttpConf) (sv : Server) (req : Request) (v : Vars)
    (np : NPath) (users : Bytes → List (Bytes × Bytes)) (authz : Option Bytes)
    (o : Bytes → Option Kind) (p : Bytes) (size : Nat) (mtime : Int)
    (hr : (routeAuth h sv req v np users authz).run o = .file p size mtime) :
    let l := (selectLocation sv.locations np.uri).getD defaultLocation
    ∃ np', np'.dir = false ∧ (np' = np ∨ ∀ s ∈ np'.segs, Safe s) ∧
      (selectLocation sv.locations np'.uri).getD defaultLocation = l ∧
      FileOf l (effective h sv l) np' p ∧
      authDenied (effective h sv l) users authz = false :=
  Spec.routeAuth_file_exact h sv req v np users authz o p size mtime hr

/-- **R15. No content without access, and no regex location silently takes a protected prefix's
URIs.** (a) If the answer hands out content (a file, a directory listing or a proxied response),
the `auth_basic` check of the location that handled the request (the chosen one, R4) passed. A
`return` answers before that check, as in nginx; its answer is its configured text or redirect,
which is not content in this sense. (b) nginx lets the
first matching regex location win over a plain (not `^~`) prefix location, so with
`location /vault/ { auth_basic …; }` and `location ~ \.png$ { }` the URI `/vault/x.png` is
answered without the password (in nginx too). `nginx -t` prints a warning for every pair of a
plain prefix location and a regex location that can match a URI under it (checked on the regex's
derivative by the prefix) without refusing everything the prefix location refuses, or with a
`return` while the prefix location refuses anyone (the `return` answers before any password or
`allow`/`deny` check, as in nginx) (`shadowWarnings`). When it prints none, then for every server,
every plain prefix location `p` and every URI under `p`'s path, the chosen location is either not
a regex location, and then its path is `p`'s or a longer one under it (a location the operator
wrote for that path, which decides as written), or a regex location that refuses every request
`p`'s `auth_basic` refuses and every client `p`'s `allow`/`deny` refuses, and has no `return` when
`p` refuses anyone. A `^~` prefix location is not checked: regexes are
never tried when it is the longest prefix, and a regex can only answer under it through a longer
plain prefix location written under it, which is itself checked. The warning does not stop the
server (nginx accepts such a configuration).
Source: nginx `auth_basic`, `location`; CWE-284, CWE-863. -/
theorem R15_content_authorized :
    (∀ (h : HttpConf) (sv : Server) (req : Request) (v : Vars) (np : NPath)
      (users : Bytes → List (Bytes × Bytes)) (authz : Option Bytes) (o : Bytes → Option Kind),
      ((routeAuth h sv req v np users authz).run o).isContent = true →
      authDenied (effective h sv ((selectLocation sv.locations np.uri).getD defaultLocation))
        users authz = false) ∧
    (∀ ds cfg w, elabConfig ds = .ok (cfg, w) →
      (∀ m ∈ shadowWarnings cfg.http, m ∈ w) ∧
      (shadowWarnings cfg.http = [] → ∀ sv ∈ cfg.http.servers, ∀ p ∈ sv.locations, p.kind = .pre →
        ∀ uri, isPrefixB p.uri uri = true →
        ∃ l, selectLocation sv.locations uri = some l ∧ l ∈ sv.locations ∧
          ((∀ re, l.kind ≠ .regex re) → isPrefixB p.uri l.uri = true) ∧
          (∀ re, l.kind = .regex re →
            (∀ users authz, authDenied (effective cfg.http sv p) users authz = true →
              authDenied (effective cfg.http sv l) users authz = true) ∧
            (∀ c, accessDenied (effective cfg.http sv p) c = true →
              accessDenied (effective cfg.http sv l) c = true) ∧
            ((∃ users authz, authDenied (effective cfg.http sv p) users authz = true) ∨
              (∃ c, accessDenied (effective cfg.http sv p) c = true) → l.ret = none)))) :=
  ⟨fun h sv req v np users authz o hc => Spec.routeAuth_content_authorized h sv req v np users authz o hc,
   fun ds cfg w h => Spec.elabConfig_no_shadow ds cfg w h⟩

/-- **R16. Credentials are checked against the user file as nginx does for `$5$` hashes, with a
bounded buffer.** Access is granted *exactly* when the `Authorization` value decodes to a user
name and password, the user file has an entry for that user with no earlier entry for the same
user (the first line wins, as in nginx), and the password verifies against that entry's hash. The
entries are the file's lines in file order: `parseUsers` of a file is the entries of its first line
followed by those of the rest, and a line gives at most one entry, so "earlier entry" means
"earlier line of the file". Any other hash format lets nobody in. A stored
SHA-256-crypt hash is used only within glibc's bounds (1000 ≤ rounds ≤ 999,999,999, a salt of at
most 16 bytes); a hash outside them, or one that does not parse, verifies no password (a line
with `rounds=10` lets nobody in). `verifyCrypt` is SHA-256-crypt exactly as Drepper's document
describes it, for every stored hash and password: a password verifies exactly when it has at most
511 bytes, the stored hash parses, and `Drepper.sha256Crypt` (the algorithm written step by step
from the document, steps 1–22) of the password, salt and rounds is the stored 43-character text.
The SHA-256 it is built on (`Drepper.H`) gives the FIPS 180-4 example digests (empty message,
`abc`, and a two-block message), evaluated by the kernel. Passwords longer
than `maxPasswordLen` (511) are refused before any hashing; for an accepted password the
setup's two repeated buffers (the password repeated its own length times, the salt repeated at
most 16 + 255 times) are under 256 KiB and 5 KiB (no allocation-based denial of service). The
compiled check (`basicOkTimed`, equal to `basicOk` by `@[csimp]`) makes exactly one SHA-256-crypt
run (`checkRun`) for every user name, known, unknown or with an unusable hash (`authRun`), with a
salt of at most 16 bytes and at most `fileRounds` rounds, the file's largest `rounds` (at least
1000); its work is then padded to a fixed count and compared in fixed steps (R60). The number of
checks is bounded by `limit_req` (R55, R57). Which entries the shell hands in for a
location is R42d: the entries `parseUsers` reads from the bytes of its `auth_basic_user_file`
(read once at startup, looked up by path), or none when the file could not be read.
Source: RFC 7617; nginx `auth_basic_user_file`; U. Drepper, "Unix crypt using SHA-256 and
SHA-512"; CWE-287, CWE-400. primary-spec -/
theorem R16_basic_auth :
    (∀ (users : List (Bytes × Bytes)) (authz : Option Bytes), basicOk users authz = true ↔
      ∃ v u p hash pre post, authz = some v ∧ basicCreds v = some (u, p) ∧
        users = pre ++ (u, hash) :: post ∧ (∀ e ∈ pre, e.1 ≠ u) ∧ verifyCrypt hash p = true) ∧
    (∀ (hash : Bytes) (r : Nat) (s e : Bytes), parseCrypt5 hash = some (r, s, e) →
      1000 ≤ r ∧ r ≤ 999999999 ∧ s.length ≤ 16) ∧
    (∀ hash pw : Bytes, parseCrypt5 hash = none → verifyCrypt hash pw = false) ∧
    (∀ h pw : Bytes, verifyCrypt h pw = true ↔
      pw.length ≤ maxPasswordLen ∧
        ∃ r s e, parseCrypt5 h = some (r, s, e) ∧ Drepper.sha256Crypt pw s r = e) ∧
    Drepper.H ByteArray.empty =
      LeanTLS.ofHex "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855" ∧
    Drepper.H (LeanTLS.ofString "abc") =
      LeanTLS.ofHex "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad" ∧
    Drepper.H (LeanTLS.ofString "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq") =
      LeanTLS.ofHex "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1" ∧
    (∀ h pw : Bytes, maxPasswordLen < pw.length → verifyCrypt h pw = false) ∧
    (∀ pw : Bytes, pw.length ≤ maxPasswordLen → (repeatB (toBA pw) (toBA pw).size).size ≤ 511 * 511) ∧
    (∀ (salt : Bytes) (k : Nat), salt.length ≤ 16 → k < 256 →
      (repeatB (toBA salt) (16 + k)).size ≤ 16 * 271) ∧
    (∀ a b : Bytes, parseUsers (a ++ 10 :: b) = parseUsers a ++ parseUsers b) ∧
    (∀ l : Bytes, (10 : UInt8) ∉ l → (parseUsers l).length ≤ 1) ∧
    (∀ (users : List (Bytes × Bytes)) (authz : Option Bytes) (u p : Bytes),
      authz.bind basicCreds = some (u, p) →
      basicOkTimed users authz =
        if maxPasswordLen < p.length then false else (checkRun users u p).1) ∧
    (∀ (users : List (Bytes × Bytes)) (u : Bytes),
      (authRun users u).1.length ≤ 16 ∧ (authRun users u).2.1 ≤ fileRounds users) :=
  ⟨Spec.basicOk_exact, Spec.parseCrypt5_glibc_bounds, Spec.verifyCrypt_refuses_unparsed,
    Spec.verifyCrypt_iff_drepper, Spec.sha_fips_empty, Spec.sha_fips_abc, Spec.sha_fips_two_block,
    fun h pw hl => Spec.verifyCrypt_long_password h pw hl,
    fun pw hl => Spec.cryptWork_bounded pw hl, Spec.saltWork_bounded, Spec.parseUsers_append,
    Spec.parseUsers_line, Spec.basicOkTimed_runs, Spec.authRun_bounds⟩

/-! ## Reverse proxy (nginx `proxy_pass`) -/

/-- **R17. The upstream gets the path that was routed, and nothing it could misread.** With
`proxy_pass` without a URI part, the upstream's target is the routed path (decoded once,
normalised) re-encoded so that only unreserved bytes, `/` and `%XX` remain, followed by the query;
decoding it gives back exactly the routed path, and no segment is one that some servers read as
`..` (`..;`, a backslash). For both `proxy_pass` forms, the whole target is made of request-target
bytes whenever the query is (R2, R13), so it has no CR, LF, space or NUL: no request splitting
towards the upstream.
Source: nginx `proxy_pass`; CWE-436 (path confusion), CWE-93. primary-spec -/
theorem R17_proxy_target (h : HttpConf) (sv : Server) (req : Request) (v : Vars) (np : NPath)
    (o : Bytes → Option Kind) (up : Upstream) (target : Bytes)
    (hr : (route h sv req v np).run o = .proxy up target) :
    (up.uri = none → ∃ p, target = withQuery p req.query ∧ percentDecode p = some np.uri ∧
      (∀ c ∈ p, proxySafeByte c = true ∨ c = 37) ∧ (∀ s ∈ np.segs, proxyAmbiguous s = false)) ∧
    ((∀ q, req.query = some q → ∀ c ∈ q, targetByteOk c = true) →
      ∀ c ∈ target, targetByteOk c = true) :=
  ⟨fun hu => Spec.route_proxy_target h sv req v np o up target hr hu,
    fun hq => Spec.route_proxy_target_clean h sv req v np o up target hr hq⟩

/-! ## Responses (RFC 9110, RFC 9112) -/

/-- **R18. No response splitting.** A rendered response head has exactly one line per header
plus the status line and the empty line: header names are reduced to token bytes (`tchar`) and
values to legal field bytes (no NUL, CR or LF), so no value from a client, a file name or the configuration can add a header
or end the head early.
Source: RFC 9112 §4–§5; CWE-113. primary-spec -/
theorem R18_no_response_splitting (code : Nat) (hs : List (Bytes × Bytes)) :
    (renderHead code hs).count 10 = hs.length + 2 ∧
    (∀ n, ∀ c ∈ cleanName n, c ≠ 0 ∧ c ≠ 10 ∧ c ≠ 13 ∧ c ≠ 32 ∧ c ≠ 58) ∧
    (∀ n, ∀ c ∈ cleanName n, isTChar c = true) ∧
    (∀ v, ∀ c ∈ cleanValue v, c ≠ 0 ∧ c ≠ 10 ∧ c ≠ 13) :=
  ⟨Spec.renderHead_lines code hs, Spec.renderHead_names_safe, Spec.cleanName_tchar,
    Spec.renderHead_values_safe⟩

/-- **R19. Every response says where it ends, and an error status is an error.** A response with
an in-memory body (`return`, error pages, listings) and a bodyless status (1xx, 204, 304) is its
head alone, with no `Content-Length` and no body; a 205 has `Content-Length: 0` and no body (R38);
any other carries `Content-Length` equal to its body length (and a `Content-Type` unless it has
none: nginx sends no type with a status it has no page for, `ctypeField`), and the body follows
unless the request was HEAD. Every file answer (whole, one part, or 416) carries a
`Content-Length` equal to the bytes that go with it; a multipart answer's is that of the body
built for it (R50). The decimal numbers the
server writes read back as the numbers it means. `return` only produces 200–599 or 444, and every
error routing produces is a 4xx or 5xx (400, 403, 404, 405, 500, or a `try_files … =code` clamped
to 400–599), unless it is a text-less `return code;`, which answers with the configured code.
Source: RFC 9110 §6.4.1, §8.6, §9.3.2, §15.5.17; RFC 9112 §6.3; nginx `return`, `try_files`.
primary-spec -/
theorem R19_response_framing :
    (∀ head code pre ct body post, bodyless code = true →
      simpleWire head code pre ct body post = renderHead code (pre ++ post)) ∧
    (∀ head code pre ct body post, bodyless code = false → code ≠ 205 →
      simpleWire head code pre ct body post =
        renderHead code (pre ++ ctypeField ct ++ [(b!"Content-Length", decDigits body.length)] ++ post) ++
          (if head then [] else body)) ∧
    (∀ mime size tag lm rr, (∀ ps, rr ≠ .multi ps) →
      (b!"Content-Length", decDigits (((rangeResponse mime size tag lm rr).body.map (·.2)).getD 0)) ∈
        (rangeResponse mime size tag lm rr).headers) ∧
    (∀ n, n < 10 ^ 18 → parseNat? (decDigits n) = some n) ∧
    (∀ args c t, parseReturn args = .ok (c, t) → (200 ≤ c ∧ c ≤ 599) ∨ c = 444) ∧
    (∀ (h : HttpConf) (sv : Server) (req : Request) (v : Vars) (np : NPath)
      (o : Bytes → Option Kind) (c : Nat), (route h sv req v np).run o = .error c →
      let l := (selectLocation sv.locations np.uri).getD defaultLocation
      (400 ≤ c ∧ c ≤ 599) ∨ sv.ret = some (c, none) ∨ (sv.ret = none ∧ l.ret = some (c, none))) :=
  ⟨fun head code pre ct body post hb => Spec.simpleWire_bodyless head code pre ct body post hb,
    fun head code pre ct body post hb h205 => Spec.simpleWire_framed head code pre ct body post hb h205,
    fun mime size tag lm rr hm => Spec.rangeResponse_framed mime size tag lm rr hm,
    Spec.parseNat_decDigits_roundtrip,
    fun args c t h => Spec.parseReturn_code args c t h,
    fun h sv req v np o c hr => Spec.route_error_code h sv req v np o c hr⟩

/-- **R20. A file response never reads outside the file, and a 206 says what it carries.**
Whatever `Range`, `If-Range` and conditional headers the client sends, the byte range a file
response sends lies within the file, and its `Content-Length` is that range's length. A 206 sends
bytes `a` to `b` of the file (`a ≤ b < size`) and says so in `Content-Range: bytes a-b/size`,
unless it is a multipart answer: then it lists at least two parts, each inside the file, together
no longer than the file (nginx's limit) or `maxMultipart`, and the body is built from them (R50).
Source: RFC 9110 §14.4, §14.6, §15.3.7; CWE-125. primary-spec -/
theorem R20_ranges_in_file (req : Request) (mime : Bytes) (size : Nat) (mtime now : Int) (tag : Bytes) :
    (∀ off len, (fileResponse req mime size mtime now tag).body = some (off, len) →
      off + len ≤ size ∧
        (b!"Content-Length", decDigits len) ∈ (fileResponse req mime size mtime now tag).headers) ∧
    ((fileResponse req mime size mtime now tag).status = 206 →
      (fileResponse req mime size mtime now tag).parts = [] →
      ∃ a b, a ≤ b ∧ b < size ∧ (fileResponse req mime size mtime now tag).body = some (a, b + 1 - a) ∧
        (b!"Content-Range",
            b!"bytes " ++ decDigits a ++ [45] ++ decDigits b ++ [47] ++ decDigits size) ∈
          (fileResponse req mime size mtime now tag).headers) ∧
    ((fileResponse req mime size mtime now tag).parts ≠ [] →
      (fileResponse req mime size mtime now tag).status = 206 ∧
      (fileResponse req mime size mtime now tag).body = none ∧
      (∀ p ∈ (fileResponse req mime size mtime now tag).parts, p.1 ≤ p.2 ∧ p.2 < size) ∧
      2 ≤ (fileResponse req mime size mtime now tag).parts.length ∧
      partsLen (fileResponse req mime size mtime now tag).parts ≤ size ∧
      partsLen (fileResponse req mime size mtime now tag).parts ≤ maxMultipart) :=
  ⟨fun off len h => Spec.fileResponse_body_in_file req mime size mtime now tag off len h,
    fun hs hp => Spec.fileResponse_partial req mime size mtime now tag hs hp,
    fun hp => Spec.fileResponse_multi req mime size mtime now tag hp⟩

/-- **R21. 304 Not Modified only when the client's copy is current.** A file is answered 304 only
for GET or HEAD, and only when `If-None-Match` lists its entity tag (weak comparison: `W/` is
ignored on both sides) or `*`, or, without `If-None-Match`, when the file was not modified after
the `If-Modified-Since` date (any of the three HTTP-date formats; an invalid date is ignored).
Equal ETags mean equal size and equal modification time in whole seconds (a time before 1970
counts as 0), so a file whose size changed, or that was modified in a later second, never matches
an old tag; a change that keeps the size within the same second does (nginx's ETag has the same
resolution).
R37 gives the whole order of evaluation, including when a 304 is sent.
Source: RFC 9110 §8.8.3, §13.1.2, §13.1.3, §13.2.2. -/
theorem R21_not_modified :
    (∀ (req : Request) (size : Nat) (tag : Bytes) (lm now : Int),
      fileAnswer req size tag lm now = .notModified →
      (req.method = b!"GET" ∨ req.method = b!"HEAD") ∧
      ((∃ inm, header? req.headers b!"if-none-match" = some inm ∧ etagMatches inm tag = true) ∨
       (header? req.headers b!"if-none-match" = none ∧
         ∃ d, (header? req.headers b!"if-modified-since").bind parseHttpDate = some d ∧ lm ≤ d))) ∧
    (∀ inm tag, etagMatches inm tag = true ↔
      ∃ t ∈ tagList inm, opaqueTag t = opaqueTag tag ∨ t = b!"*") ∧
    (∀ (s s' : Nat) (m m' : Int), etag s m = etag s' m' → s = s' ∧ m.toNat = m'.toNat) :=
  ⟨Spec.fileAnswer_304, Spec.etagMatches_iff, Spec.etag_injective⟩

/-- **R22. gzip is lossless and only used when it may be.** Decompressing what the gzip encoder
produces gives back the original bytes, for every input and level. A gzip encoding is chosen only
when the client accepts gzip, did not ask for a range, `gzip on` is in effect and the file is at
most `gzipMaxSize` (bounded memory). A client that lists `gzip;q=0` never gets gzip, whatever
else it lists (`*` stands only for codings not named).
Source: RFC 1952; RFC 9110 §8.4, §12.5.3; nginx `gzip`. -/
theorem R22_gzip :
    (∀ (data : ByteArray) (level : UInt8) (maxOut : Nat), data.size ≤ maxOut →
      Zip.Native.GzipDecode.decompressSingle (Zip.Native.GzipEncode.compress data level) maxOut =
        .ok data) ∧
    (∀ eff req mime size, gzipApplies eff req mime size = true →
      acceptsGzip req.headers = true ∧ header? req.headers b!"range" = none ∧
        eff.gzip = some true ∧ size ≤ gzipMaxSize) ∧
    (∀ hs, ∀ i ∈ aeItems hs, i.1 = b!"gzip" → aeRefused i.2 = true → acceptsGzip hs = false) :=
  ⟨fun data level maxOut h => Spec.gzip_roundtrip data level maxOut h,
    fun eff req mime size h => Spec.gzipApplies_requires eff req mime size h,
    fun hs i hi hg hr => Spec.acceptsGzip_refused hs i hi hg hr⟩

/-- **R23. Directory listings cannot inject markup or point elsewhere.** The page is fixed markup
around the HTML-escaped `$uri` and one row per entry not starting with `.`; a row is
`<a href="LINK">NAME</a>` and then bytes without `"`, `&`, `<`, `>`. File names are HTML-escaped
(no `<`, `>`, `"`); every link stays inside its attribute (no `"`, `&`, `<`, `>`) and is a relative
path inside the listed directory (no `:` and no `/` before the directory slash), so a file called
`javascript:alert(1)` or `//evil` stays a file name.
Source: CWE-79; RFC 3986 §4.2; nginx `autoindex`. -/
theorem R23_listing_inert :
    (∀ b, ∀ c ∈ htmlEscape b, c ≠ 60 ∧ c ≠ 62 ∧ c ≠ 34) ∧
    (∀ e : Entry, ∃ seg, (∀ c ∈ seg, c ≠ 58 ∧ c ≠ 47) ∧
      (autoindexHref e = seg ∨ autoindexHref e = seg ++ [47])) ∧
    (∀ e : Entry, ∀ c ∈ autoindexHref e, c ≠ 34 ∧ c ≠ 38 ∧ c ≠ 60 ∧ c ≠ 62) ∧
    (∀ (uri : Bytes) (es : List Entry), ∃ rows : List Bytes,
      autoindexPage uri es =
        b!"<html>\r\n<head><title>" ++ b!"Index of " ++ htmlEscape uri ++
          b!"</title></head>\r\n<body>\r\n<h1>" ++ b!"Index of " ++ htmlEscape uri ++
          b!"</h1><hr><pre><a href=\"../\">../</a>\r\n" ++ rows.flatten ++
          b!"</pre><hr></body>\r\n</html>\r\n" ∧
      ∀ row ∈ rows, ∃ e ∈ es, e.name.head? ≠ some 46 ∧ ∃ shown tail,
        row = b!"<a href=\"" ++ autoindexHref e ++ b!"\">" ++ htmlEscape shown ++ b!"</a>" ++ tail ∧
        ∀ c ∈ tail, c ≠ 34 ∧ c ≠ 38 ∧ c ≠ 60 ∧ c ≠ 62) :=
  ⟨Spec.htmlEscape_no_markup, Spec.autoindexHref_relative, Spec.autoindexHref_attr_safe,
    Spec.autoindexPage_shape⟩

/-! ## Virtual hosts and variables (nginx `server_name`) -/

/-- **R24. The server block is chosen as nginx does, and only for hosts it names.** A connection
only reaches the servers of the address it was accepted on: the chosen server is a configured one,
restricted to its `listen`s on the connection's port, each of which names the connection's local
address or, when no server names that address on the port, every address; so a server that
listens on `127.0.0.1` alone is never chosen for a connection to another address, whatever `Host`
it sends. The chosen server is configured and listens on the request's port. If some server on that port names the
host exactly, the chosen one does. A server chosen by wildcard has a `*.dom`/`.dom` name that
matches the host (with the dot boundary: `*.example.com` does not match `evil-example.com`), and
the longest matching wildcard wins. The order is nginx's and the choice is determined, not only
valid: the first server that names the host exactly; else the first of the longest matching
wildcards; else (no server names the host) the `default_server` on the port, else the first server
on it. A request without a host goes to the first server with the empty name (`server_name ""`,
or no `server_name`, nginx's default), else to the same fallback. Trailing wildcards and regex names are refused by `nginx -t`.
Source: nginx documentation, `server_name`, "How nginx processes a request". primary-spec -/
theorem R24_server_choice (servers : List Server) (port : Nat) :
    (∀ host s, selectServer servers port host = some s →
      s ∈ servers ∧ s.listens.any (·.port == port) = true) ∧
    (∀ h s, s ∈ serversOn servers port → h ∈ s.names →
      ∃ s', selectServer servers port (some h) = some s' ∧ h ∈ s'.names) ∧
    (∀ h s, bestWildcard h (serversOn servers port) = some s →
      s ∈ serversOn servers port ∧
        ∃ p ∈ s.names, (p.head? = some 42 ∨ p.head? = some 46) ∧ nameMatches p h = true) ∧
    (∀ h s, bestWildcard h (serversOn servers port) = some s →
      ∀ s' ∈ serversOn servers port, wildScore h s' ≤ wildScore h s) ∧
    (∀ dom host, nameMatches (b!"*." ++ dom) host = true → ∃ p, host = p ++ (46 :: dom)) ∧
    (∀ host, (∀ h, host = some h →
        (∀ s ∈ serversOn servers port, h ∉ s.names) ∧ bestWildcard h (serversOn servers port) = none) →
      (host = none → ∀ s ∈ serversOn servers port, s.hasEmptyName = false) →
      selectServer servers port host =
        ((serversOn servers port).find? (·.listens.any fun l => l.port == port && l.default) <|>
          (serversOn servers port).head?)) ∧
    (∀ (la : ClientAddr) host s, selectServer (localServers servers la port) port host = some s →
      ∃ s0 ∈ servers, s = { s0 with listens := s.listens } ∧ s.listens ≠ [] ∧
        ∀ l ∈ s.listens, l ∈ s0.listens ∧ l.port = port ∧
          ((la.unmapped ≠ .unknown ∧ listenAddr l = some la.unmapped) ∨
           (listenAddr l = none ∧ ∀ s' ∈ servers, ∀ l' ∈ s'.listens, l'.port = port →
              la.unmapped = .unknown ∨ listenAddr l' ≠ some la.unmapped))) ∧
    (∀ h, (∃ s ∈ serversOn servers port, h ∈ s.names) →
      selectServer servers port (some h) = (serversOn servers port).find? (·.names.contains h)) ∧
    (∀ h s pre post, (∀ x ∈ serversOn servers port, h ∉ x.names) →
      serversOn servers port = pre ++ s :: post → 0 < wildScore h s →
      (∀ x ∈ pre, wildScore h x < wildScore h s) → (∀ x ∈ post, wildScore h x ≤ wildScore h s) →
      selectServer servers port (some h) = some s) ∧
    selectServer servers port none =
      ((serversOn servers port).find? (·.hasEmptyName) <|>
        (serversOn servers port).find? (·.listens.any fun l => l.port == port && l.default) <|>
        (serversOn servers port).head?) :=
  ⟨fun host s h => Spec.selectServer_port servers port host s h,
    fun h s hs hn => Spec.selectServer_exact servers port h s hs hn,
    fun h s hb => Spec.selectServer_wildcard servers port h s hb,
    fun h s hb => Spec.bestWildcard_longest h _ s hb,
    fun dom host h => Spec.nameMatches_wildcard dom host h,
    fun host hno hnone => Spec.selectServer_fallback servers port host hno hnone,
    fun la host s h => Spec.selectServer_local servers la port host s h,
    fun h hex => Spec.selectServer_exact_first servers port h hex,
    fun h s pre post hno hc hpos hpre hpost =>
      Spec.selectServer_wildcard_first servers port h s pre post hno hc hpos hpre hpost,
    Spec.selectServer_no_host servers port⟩

/-- **R25. `$server_name` comes from the configuration, and `$request_uri` never names a host.**
`$server_name` is the `serverName` the server sets from the chosen `server` block (its first
name). `$request_uri` is the `requestUri` the server sets from the request's `originTarget`, which
always starts with `/`: for `GET http://evil.com/x HTTP/1.1` it is `/x`. It may start with `//`
(`GET //evil.com/x`), so `$request_uri` alone is not a safe `Location`: R33 says how every
redirect is made safe (`redirectTarget`), and `nginx -t` refuses `$server_name` in a redirect of
a server without a name. So `return 301 https://$server_name$request_uri;` cannot be steered to a
host the client names (open redirect, cache poisoning).
Not covered: that the shell fills `serverName` and `requestUri` this way (`Main.lean`, outside
this contract, item 1).
Source: nginx `$server_name`, `$request_uri`; RFC 9112 §3.2.2; CWE-601. primary-spec -/
theorem R25_server_name_from_config :
    (∀ v : Vars, v.lookup b!"server_name" = some v.serverName) ∧
    (∀ v : Vars, v.lookup b!"request_uri" = some v.requestUri) ∧
    (∀ (head : Bytes) (r : Request), parseRequest head = .ok r → r.originTarget.head? = some 47) :=
  ⟨Spec.lookup_server_name, fun v => by simp [Vars.lookup],
    fun head r h => Spec.parseRequest_originTarget_rooted head r h⟩

/-! ## Protocol details the shell relies on (RFC 9110) -/

/-- **R26. Small RFC MUSTs.** `100 Continue` is only ever wanted for an HTTP/1.1 client
(RFC 9110 §10.1.1). A 405 from routing carries `Allow: GET, HEAD` (§15.5.6). Every `401`
challenge header is a token name with a legal value (§11.6.1).
Source: RFC 9110. -/
theorem R26_rfc_musts :
    (∀ r : Request, r.wants100Continue = true → r.minor = 1) ∧
    (∀ eff : Settings, (b!"Allow", b!"GET, HEAD") ∈ errorExtraHeaders eff 405) ∧
    (∀ eff : Settings, ∀ hv ∈ authChallenge eff, isToken hv.1 = true ∧ validValue hv.2 = true) :=
  ⟨Spec.wants100_only_http11, Spec.errorExtraHeaders_405, Spec.authChallenge_valid⟩

/-! ## Configuration (`nginx.conf`, `nginx -t`) -/

/-- **R27. The configuration means what its text says.** If `nginx -t` accepts a configuration,
it has exactly one `http` block; its servers are the `server` blocks, in text order; each server's
locations are its `location` blocks, in text order (R4's "first matching regex" is the first in
the file); and the `auth_basic` that guards a location is the one written in that location's
block, else in its server's block, else in the `http` block (also for a request that matches no
location). A block has at most one `auth_basic`, and a server has no two locations nginx would
call duplicates (a second `location /a` used to shadow the first one's `auth_basic`). Quoted
strings decode as in nginx: `\"` and `\\` (and `\'`, `\n`, `\t`, `\r`) are escapes and any other
backslash is kept (`"^/admin/\d+"` used to lose its backslash, so the guarded regex location
never matched: fail-open).
R46 states the same for the location heads, `root`, `alias` and `auth_basic_user_file`, and for
the configuration the server runs after the `-p` prefix is applied.
Source: nginx documentation, `auth_basic`, `location`; nginx `src/core/ngx_conf_file.c`.
primary-spec -/
theorem R27_config_faithful :
    (∀ ds cfg w, elabConfig ds = .ok (cfg, w) →
      ∃ hd hb, httpDirs ds = [hd] ∧ hd.block = some hb ∧
        Forall2 (fun sd sv => ∃ sb, sd.block = some sb ∧
            (effective cfg.http sv defaultLocation).authBasic = (authOf sb <|> authOf hb) ∧
            Forall2 (fun ld l => ∃ lb, ld.block = some lb ∧
                (effective cfg.http sv l).authBasic = (authOf lb <|> (authOf sb <|> authOf hb)))
              (locDirs sb) sv.locations)
          (serverDirs hb) cfg.http.servers) ∧
    (∀ d sv, elabServer d = .ok sv → ∃ body, d.block = some body ∧
      Forall2 (fun c l => elabLocation c = .ok l) (locDirs body) sv.locations ∧
      (sv.locations.filterMap locKey).Nodup ∧ body.countP (·.name == b!"auth_basic") ≤ 1) ∧
    (∀ d l, elabLocation d = .ok l → ∃ body, d.block = some body ∧
      body.countP (·.name == b!"auth_basic") ≤ 1) ∧
    (∀ w rest : Bytes, takeQuoted 34 (escQ w ++ 34 :: rest) = some (w, rest)) ∧
    lex b!"\"\\d\" '\\'' \"a\\\"b\\n\" \"\\\\\" \"\\.\"" =
      .ok [.word b!"\\d", .word b!"'", .word b!"a\"b\n", .word b!"\\", .word b!"\\."] := by
  refine ⟨Spec.elabConfig_auth_faithful, ?_, ?_, Spec.takeQuoted_escaped, Spec.vector_lex_escapes⟩
  · intro d sv h
    obtain ⟨body, hb, _, hF, hN⟩ := Spec.elabServer_locations d sv h
    obtain ⟨body', _, hb', sv0, hf, _, _⟩ := elabServer_ok d sv h
    have hbb : body' = body := Option.some.inj (hb'.symm.trans hb)
    subst hbb
    exact ⟨body', hb, hF, hN, (Spec.fold_auth_at_most_once _ _ serverStep_settings body' _ sv0 hf).2⟩
  · intro d l h
    obtain ⟨body, hb, kind, uri, _, hf⟩ := elabLocation_ok d l h
    exact ⟨body, hb, (Spec.fold_auth_at_most_once _ _ (locStep_settings _) body _ l hf).2⟩

/-- **R28. Closed world: `nginx -t` refuses what the server would not enforce.** If `nginx -t`
accepts a configuration, every directive in it (at main level, in `events`, `http`, every
`server` and every `location`) is accepted where it stands: implemented and allowed there, or a
listed no-effect knob (`worker_processes`, `sendfile`, and the timeout knobs, whose built-in 60 s
limits apply instead, …). No unknown or misplaced directive is skipped. Its arguments pass
`argsError` (part of `Accepted`): in `return` and `try_files` only variables routing knows
(`Spec.lookup_isSome_iff`; regex captures `$1` … `$9` are known, R68, unknown names are refused), in
directives used as written (`alias`, `root`, `index`, `error_page`, `add_header`, …) no variable at
all (`proxy_pass` takes regex captures only, in a regex location), an absolute `index` name only as the last one and only a path that normalises, and a `return` redirect only with a safe host (R33)
(`Spec.argsError_expanding`, `Spec.argsError_literal`). The access-control and header-rewriting directives of stock nginx that are not
implemented (`satisfy`, `limit_except`, `if`, `rewrite`, `ssl_verify_client`, `set_real_ip_from`,
`auth_request`, `proxy_hide_header`, …) are on no no-effect list, are refused in every
block, and a configuration with one in any location is refused: an operator who writes
`satisfy any;` never gets a server that silently ignores it (`allow`/`deny` themselves are
implemented, R39). Every effective `add_header` is a
token name with a legal value and never a framing field (`Content-Length`, `Transfer-Encoding`,
`Connection`), and every `error_page` code is one an error page can be shown for. A `listen`
address must be an IP address, `*` or `localhost` (a host name could be neither bound nor
matched against the connection's address, R24; pinned by a vector, not proved for all texts), and a redirect that uses `$server_name` in a
server without a name is refused (R33).
Source: CWE-1188 (insecure default), CWE-284; nginx `nginx -t`. -/
theorem R28_closed_world :
    (∀ ds cfg w, elabConfig ds = .ok (cfg, w) →
      (∀ d ∈ ds, Accepted .main d) ∧
      (∀ d ∈ ds, d.name = b!"events" → ∃ eb, d.block = some eb ∧ ∀ e ∈ eb, Accepted .events e) ∧
      ∃ hd hb, httpDirs ds = [hd] ∧ hd.block = some hb ∧ (∀ c ∈ hb, Accepted .http c) ∧
        ∀ sd ∈ serverDirs hb, ∃ sb, sd.block = some sb ∧ (∀ c ∈ sb, Accepted .server c) ∧
          ∀ ld ∈ locDirs sb, ∃ lb, ld.block = some lb ∧ ∀ c ∈ lb, Accepted .location c) ∧
    (∀ n ∈ securityNames, n ∉ silentDirectives ∧ n ∉ ignoredDirectives ∧ Known.ofName n = none) ∧
    (∀ ctx d, (d.name ∈ securityNames ∨ d.name ∈ securityRejected.map Prod.fst) →
      ¬ Accepted ctx d) ∧
    (∀ (ds : List Directive) (hd : Directive) (hb sb lb : List Directive) (sd ld c : Directive),
      hd ∈ ds → hd.name = b!"http" → hd.block = some hb →
      sd ∈ hb → sd.name = b!"server" → sd.block = some sb →
      ld ∈ sb → ld.name = b!"location" → ld.block = some lb →
      c ∈ lb → (c.name ∈ securityNames ∨ c.name ∈ securityRejected.map Prod.fst) →
      ∀ r, elabConfig ds ≠ .ok r) ∧
    (∀ ds cfg w, elabConfig ds = .ok (cfg, w) →
      ∀ sv ∈ cfg.http.servers, ∀ l, (l ∈ sv.locations ∨ l = defaultLocation) →
        (∀ e ∈ (effective cfg.http sv l).addHeaders.getD [],
          isToken e.1 = true ∧ validValue e.2 = true ∧ lowerB e.1 ∉ framingHeaders) ∧
        (∀ p ∈ (effective cfg.http sv l).errorPages.getD [], errorPageCodeOk p.1 = true)) ∧
    (parseListen [b!"admin.internal:8080"]).toOption.isNone = true :=
  ⟨Spec.elabConfig_closed_world, Spec.securityNames_not_ignored, Spec.classify_security,
    fun ds hd hb sb lb sd ld c h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 =>
      Spec.elabConfig_rejects_security_in_location ds hd hb sb lb sd ld c h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11,
    Spec.elabConfig_headers_ok, Spec.vector_listen_parse.2.2.2⟩

/-! ## End to end: internal redirects and `error_page` -/

/-- **R29. Access control and confinement hold for the whole answer, across internal redirects
and `error_page`.** `serveRequest` is the answer the server sends: it picks the server, normalises
the path, and follows index files, `try_files` fallbacks and `error_page` targets for at most 10
hops (then a 500, nginx's redirection-cycle limit). For every configuration, request, credential
and file system: a file it answers with is the file of a path of safe segments, not a directory
path, in the location that path selects, whose `auth_basic` let the request's `Authorization` through, and it is sent with that location's
settings (also when it is an `error_page`); any content it hands out (file, listing, proxied
response) is what `routeAuth` gave on some hop whose check passed; and every path it looks at, on
every hop, is under the directory of the location selected by a path of safe segments (R7, R14
and R15 end to end). That path is not always the hop's own: a `try_files` entry of another
location is looked at (when that location is not protected) under the directory of the location
handling the hop, so part 3 names *a* location of the request's server, not the one the looked-at
path selects; for prefix locations with one `root`, as on hackme.click, that is the same
directory. It holds for every `vars` and `users`; the ones the shell passes are
`requestVars` (client = the TCP peer) and `usersFor` of the user files it read (R42d).
Source: nginx `auth_basic`, `index`, `try_files`, `error_page`; CWE-22, CWE-284, CWE-863.
primary-spec -/
theorem R29_end_to_end (h : HttpConf) (port : Nat) (req : Request) (vars : Server → Vars)
    (users : Bytes → List (Bytes × Bytes)) (o : Bytes → Option Kind) :
    (∀ p size mtime eff err,
      (serveRequest h port req vars users).run o = .file p size mtime eff err →
      ∃ sv np', selectServer h.servers port req.host = some sv ∧ np'.dir = false ∧
        (∀ s ∈ np'.segs, Safe s) ∧
        (let l := (selectLocation sv.locations np'.uri).getD defaultLocation
         FileOf l (effective h sv l) np' p ∧
         authDenied (effective h sv l) users (header? req.headers b!"authorization") = false ∧
         eff = effective h sv l)) ∧
    (∀ a, ((serveRequest h port req vars users).run o).source = some a →
      a.isContent = true ∧ ∃ sv np' req' v', selectServer h.servers port req.host = some sv ∧
        (routeAuth h sv req' v' np' users (header? req.headers b!"authorization")).run o = a ∧
        authDenied (effective h sv ((selectLocation sv.locations np'.uri).getD defaultLocation))
          users (header? req.headers b!"authorization") = false) ∧
    (serveRequest h port req vars users).Confined (fun p =>
      ∃ sv, ∃ np : NPath, selectServer h.servers port req.host = some sv ∧
        (∀ s ∈ np.segs, Safe s) ∧
        (let l := (selectLocation sv.locations np.uri).getD defaultLocation
         Under (baseOf l (effective h sv l)) p)) ∧
    (∀ c np q m e, serveLoop c 0 np q m e = .done (.cycle np.uri) ∧ maxHops = 10 ∧
      ∃ body, cycleFinal c.h = .simple 500 b!"text/html" body []) :=
  ⟨fun p size mtime eff err hr =>
      Spec.serveRequest_file_exact h port req vars users o p size mtime eff err hr,
    fun a hs => Spec.serveRequest_content_authorized h port req vars users o a hs,
    Spec.serveRequest_confined h port req vars users,
    fun c np q m e => Spec.serveLoop_exhausted c np q m e⟩

/-! ## Connections (RFC 9112) -/

/-- **R30. Where a request ends is decided once, and as a front proxy decides it.** When `frame`
says a request is ready, the buffer is exactly: empty-line bytes (CR/LF, ignored before a request,
RFC 9112 §2.2), the head, the empty line that ends it (LF LF or LF CR LF; no earlier empty line
ends it), a body of exactly `Content-Length` bytes within the limit, and the rest, where the next
request starts; the head parses to the request (R1); a chunked body is framed as R34 says. Scanning only the newly read bytes gives the
same verdict as scanning the whole buffer. Every other verdict that answers is a refusal that
closes the connection: a head too large (`tooLarge`, which the shell answers with `tooLargeCode`:
414 when the request line itself is longer than `maxTarget`, else 431; R38), 413 (body over the
limit), or the head's own parse error. The connection stays open exactly when `keepalive_timeout` is not 0, the client asked for
keep-alive, the status leaves the stream in order and the response was completely framed; the
`Connection` header says what the server decided when it wrote the head (`keepalive_timeout 0`
always says `close`); a relayed body that ends early (the other server closes before the length
its head gave) closes the connection, whatever the head said (R42c), since a streaming proxy has
written the head before it can know.
The shell's loop asks `frame` only through `connStep`, which cuts the buffer at these positions;
that the requests it answers on a connection are consecutive wires of the stream is R42a.
Source: RFC 9112 §2.2, §6.3, §9.3, §9.6; CWE-444 (request smuggling). primary-spec -/
theorem R30_framing :
    (∀ buf k mb req hs he bs be, frame buf k mb = .ready req hs he bs be →
      let l := buf.data.toList
      l = l.take hs ++ l.extract hs he ++ l.extract he bs ++ l.extract bs be ++ l.drop be ∧
      (∀ c ∈ l.take hs, c = 10 ∨ c = 13) ∧
      (l.extract he bs = [10, 10] ∨ l.extract he bs = [10, 13, 10]) ∧
      parseRequest (l.extract hs he) = .ok req ∧
      (l.extract bs be).length = req.contentLength ∧ req.contentLength ≤ mb ∧ be ≤ buf.size ∧
      ∀ j, max hs k ≤ j → j < he → headEndAt buf j = none) ∧
    (∀ buf k mb, NoEndBefore buf k → frame buf k mb = frame buf 0 mb) ∧
    (∀ buf k mb code, (frame buf k mb).rejectCode = some code →
      frame buf k mb = .tooLarge ∨ code = 413 ∨ ∃ hs he, frame buf k mb = .bad code hs he ∧
        parseRequest (buf.data.toList.extract hs he) = .error code) ∧
    (∀ buf, tooLargeCode buf = 414 ∨ tooLargeCode buf = 431) ∧
    (∀ ka req code complete,
      (keepAfter ka req code complete = true ↔
        ka ≠ 0 ∧ req.keepAlive = true ∧ code ∉ closesStream ∧ complete = true) ∧
      (ka = 0 → connHeader (keepAfter ka req code complete) = (b!"Connection", b!"close"))) ∧
    connHeader true = (b!"Connection", b!"keep-alive") ∧
    connHeader false = (b!"Connection", b!"close") :=
  ⟨fun buf k mb req hs he bs be h => Spec.frame_ready buf k mb req hs he bs be h,
    fun buf k mb hk => Spec.frame_incremental buf k mb hk,
    fun buf k mb code h => Spec.frame_reject_sent buf k mb code h,
    fun buf => (Spec.tooLargeCode_spec buf).1,
    fun ka req code complete =>
      ⟨(Spec.keepAfter_spec ka req code complete).1, (Spec.keepAfter_spec ka req code complete).2.1⟩,
    (Spec.keepAfter_spec 0 default 0 false).2.2.1, (Spec.keepAfter_spec 0 default 0 false).2.2.2⟩

/-! ## Reverse proxy, both directions (RFC 9110, RFC 9112) -/

/-- **R31. Proxy heads are unambiguous in both directions.** Towards the upstream: exactly one
`Host` (the configured upstream's); exactly one `Content-Length`, equal to the forwarded body's
length, when there is a body or the method is POST/PUT/PATCH, and none otherwise; no hop-by-hop
field and none the client names in `Connection`; one line per field, so no request splitting.
Back towards the client: no hop-by-hop, framing or proxy-set field of the upstream and none it
names in `Connection`; a `Content-Length` exactly when the upstream body's length is known, and
then exactly one, with that length; no `Transfer-Encoding` among `clientFields` (`add_header` can
add neither; the shell adds `Transfer-Encoding: chunked` only through `relayFields` when it
re-chunks a body of unknown length for an HTTP/1.1 client, R48). The
upstream's framing is accepted only when it is unambiguous (else 502); an interim 1xx answer is
never taken as the final one (`upstreamVerdict` gives a final answer only for 200–599; R35 says
how interim answers are relayed). The request the shell actually sends is `proxyHead` of
`proxyPlan`'s fields: `upstreamFields` plus `proxy_set_header`, `Max-Forwards` and `Via`, for
which R36 restates the `Host`, `Content-Length`, hop-by-hop and line-count promises (`Host` may
then be the configured `proxy_set_header Host` value); R45 proves that it is these bytes the shell
writes. The relay of the upstream body is `RelaySt.feed` (R42c), and R45 proves that the bytes
the shell writes to the client are exactly `RelaySt.run` of the bytes read. (Three earlier
conjuncts, about `upstreamHead`, `Dechunk` and `relayCounted`, which the server no longer calls,
were removed; their theorems stay in the specification.)
Source: RFC 9110 §7.6.1, §8.6, §15.2; RFC 9112 §6.3, §7.1; CWE-444, CWE-113. primary-spec -/
theorem R31_proxy_heads :
    (∀ host m hs n, (upstreamFields host m hs n).filter (fun f => wireName f.1 == b!"host") =
      [(b!"Host", host)]) ∧
    (∀ host m hs n,
      (upstreamFields host m hs n).filter (fun f => wireName f.1 == b!"content-length") =
        if n > 0 || needsLength m then [(b!"Content-Length", decDigits n)] else []) ∧
    (∀ hs, ∀ f ∈ forwardable hs, f ∈ hs ∧ wireName f.1 ∉ hopByHop ∧ wireName f.1 ∉ connTokens hs) ∧
    (∀ hs, ∀ f ∈ relayable hs,
      f ∈ hs ∧ wireName f.1 ∉ hiddenUpstream ∧ wireName f.1 ∉ connTokens hs) ∧
    (∀ tokens date code hs fr adds keep,
      (clientFields (baseHeaders tokens date) code hs fr adds keep).filter
          (fun f => wireName f.1 == b!"content-length") =
        (match fr with | .length n => [(b!"Content-Length", decDigits n)] | _ => []) ∧
      (clientFields (baseHeaders tokens date) code hs fr adds keep).filter
          (fun f => wireName f.1 == b!"transfer-encoding") = []) ∧
    (∀ code hs fr, upstreamFraming code hs = some fr →
      (fr = .none ↔ bodyless code = true) ∧
      (∀ n, fr = .length n → headerVals hs b!"transfer-encoding" = [] ∧
        headerVals hs b!"content-length" ≠ [] ∧
        ∀ v ∈ headerVals hs b!"content-length", parseNat? v = some n) ∧
      (fr = .chunked → headerVals hs b!"content-length" = [] ∧
        (headerVals hs b!"transfer-encoding").map (fun v => lowerB (trimWS v)) = [b!"chunked"]) ∧
      (fr = .close →
        headerVals hs b!"content-length" = [] ∧ headerVals hs b!"transfer-encoding" = [])) ∧
    (∀ head code hs fr, upstreamVerdict head = .final code hs fr →
      200 ≤ code ∧ code ≤ 599 ∧ upstreamFraming code hs = some fr ∧
        ∃ fs, parseUpstreamHead head = some (code, fs) ∧ fs = hs) :=
  ⟨Spec.upstreamFields_host, Spec.upstreamFields_cl, Spec.forwardable_spec, Spec.relayable_spec,
    fun tokens date code hs fr adds keep =>
      ⟨Spec.clientFields_cl tokens date code hs fr adds keep,
        Spec.clientFields_te tokens date code hs fr adds keep⟩,
    fun code hs fr h => Spec.upstreamFraming_spec code hs fr h,
    fun head code hs fr h => Spec.upstreamVerdict_final head code hs fr h⟩

/-! ## Error answers and logs -/

/-- **R32. Error answers keep their headers, and logs cannot be forged.** Every 405 the server
sends carries `Allow: GET, HEAD`, also when an `error_page` answers it with a listing or a page;
an `error_page` file sent for an error carries that error's own headers from the location that
raised it (`WWW-Authenticate` for a 401 from `auth_basic`, `Allow` for a 405), as nginx does:
some hop of the request, on a path of safe segments, was answered with that error by `routeAuth`
or refused with it by its `limit_req`/`limit_conn` limit (the status the limiter's gates
recorded, R57), and the headers are that path's location's. In
the logs, every request byte is escaped to printable ASCII without `"`, so an access-log line is
exactly one line whatever the request line, `Referer` and `User-Agent` carry, and the
redirection-cycle error message is one printable line.
Source: RFC 9110 §11.6.1, §15.5.2, §15.5.6; nginx `error_page`, `log_format escape=default`;
CWE-117. -/
theorem R32_errors_and_logs (h : HttpConf) (port : Nat) (req : Request) (vars : Server → Vars)
    (users : Bytes → List (Bytes × Bytes)) (o : Bytes → Option Kind) :
    (∀ ct body ex, (serveRequest h port req vars users).run o = .simple 405 ct body ex →
      (b!"Allow", b!"GET, HEAD") ∈ ex) ∧
    (∀ dir uri ex, (serveRequest h port req vars users).run o = .listing dir uri 405 ex →
      (b!"Allow", b!"GET, HEAD") ∈ ex) ∧
    (∀ p size mtime eff code ex,
      (serveRequest h port req vars users).run o = .file p size mtime eff (some (code, ex)) →
      ∃ sv, ∃ np : NPath, ∃ req' v', selectServer h.servers port req.host = some sv ∧
        (∀ s ∈ np.segs, Safe s) ∧
        ((routeAuth h sv req' v' np users (header? req.headers b!"authorization")).run o = .error code ∨
          ∃ n, (vars sv).gates.refusedAt n = some code) ∧
        ex = errorExtraHeaders
          (effective h sv ((selectLocation sv.locations np.uri).getD defaultLocation)) code) ∧
    (∀ b, ∀ c ∈ logEscape b, 32 ≤ c ∧ c < 127 ∧ c ≠ 34) ∧
    (∀ peer time reqLine status sent referer ua,
      (accessLine peer time reqLine status sent referer ua).count 10 = 1 ∧
      (accessLine peer time reqLine status sent referer ua).getLast? = some 10) ∧
    (∀ uri, ∀ c ∈ cycleLogLine uri, 32 ≤ c ∧ c < 127) := by
  have hallow := Spec.serveRequest_405_allow h port req vars users o
  refine ⟨fun ct body ex hr => ?_, fun dir uri ex hr => ?_,
    fun p size mtime eff code ex hr =>
      Spec.serveRequest_errorPage_hop h port req vars users o p size mtime eff code ex hr,
    Spec.logEscape_safe, Spec.accessLine_one_line, Spec.cycleLogLine_safe⟩
  · rw [hr] at hallow; exact hallow rfl
  · rw [hr] at hallow; exact hallow rfl

/-! ## Redirects -/

/-- **R33. A `Location` comes only from the configuration or the directory slash, and stays on
this server unless the configuration says otherwise.** Routing answers with a redirect only for a
`return` with a redirect code (301, 302, 303, 307, 308), whose `Location` is `redirectTarget` of
its text, or for a directory requested without its trailing slash, redirected to the same path
plus `/` (percent-encoded) with the request's own query (`dirRedirect`, which for every path
`normalizePath` gives except `/` and a query of URL bytes is exactly that). Every such `Location`
has only printable bytes (a space, control byte or DEL is percent-encoded, never dropped; in the
decoded `$uri`, `$document_uri` and regex captures `%`, `?`, `#` and `\` are percent-encoded as
well, `redirectVars`, so the `Location` names the path they hold) and is a path with exactly one
leading `/`
(never `//` or `/\`, which a browser reads as another host), or `scheme://` followed by a
non-empty host (its first byte not `:`), or a relative path without a scheme; it is absolute only
when the configured text writes `scheme://` (or `$scheme://`). An absolute `Location` never
carries userinfo (`@`) and its authority never ends early: whatever the request, the authority is
the text's own (`authText`, a written host or `$host`/`$server_name`, optionally followed by
`:$server_port`, with `@ / \ ? #` of a value percent-encoded) and what follows it starts a path,
query or fragment (a variable right
after the host gets a `/`: `https://example.com$args` with `?@evil.com/x` gives
`https://example.com/@evil.com/x`). A host written out in the text is the `Location`'s host for
every request, and `nginx -t` accepts a redirect text only if its host is `$host`,
`$server_name` or written out non-empty, without `@` and without a space or control byte. So `return 302 $request_uri;` answers `GET //evil.com/` with `/evil.com/`, and
`https://$server_name$request_uri` cannot become `https:////evil.com/x` (`nginx -t` refuses it
in a server without a name). For every configuration, request, credential and file system, every
`Location` field of an in-memory answer the shell sends (`answerRequest`) is such a value, or the
operator's own literal of the chosen server: an `error_page` URL or an `add_header` entry.
Nothing from the request's `Host` reaches a `Location` unless the configuration writes `$host`
(paths stay relative references, RFC 9110 §10.2.2, as with nginx's `absolute_redirect off`).
Not covered: `Location` fields of proxied answers (the upstream's, relayed as R31 and R40d say)
and of `add_header` on file answers (configuration literals).
Source: RFC 9110 §10.2.2, §15.4; RFC 3986 §3; WHATWG URL; nginx `return`, `absolute_redirect`;
CWE-601. primary-spec -/
theorem R33_redirects :
    (∀ (h : HttpConf) (sv : Server) (req : Request) (v : Vars) (np : NPath)
      (o : Bytes → Option Kind) (c : Nat) (loc : Bytes),
      (route h sv req v np).run o = .redirect c loc →
      let l := (selectLocation sv.locations np.uri).getD defaultLocation
      (∃ t, (sv.ret = some (c, some t) ∨ (sv.ret = none ∧ l.ret = some (c, some t))) ∧
        redirectCodes.contains c = true ∧ loc = redirectTarget v t) ∨
      (sv.ret = none ∧ l.ret = none ∧ c = 301 ∧
        loc = dirRedirect np req.query)) ∧
    (∀ (c : ServeCtx) (np : NPath) (q : Option Bytes) (m : Bytes)
      (err : Option (Nat × List (Bytes × Bytes))) (code : Nat) (loc : Bytes),
      ∃ (body : Bytes) (hs : List (Bytes × Bytes)), hopOf c np q m err (.redirect code loc) =
        .final (.simple code b!"text/html" body ((b!"Location", loc) :: hs))) ∧
    (∀ (abs : Bool) (e : Bytes),
      (∀ c ∈ redirectLocation abs e, locByteOk c = true) ∧
      ((∃ rest, redirectLocation abs e = 47 :: rest ∧ ∀ c, rest.head? = some c → isSlashB c = false) ∨
       (∃ s a rest, splitScheme (redirectLocation abs e) = some (s, 47 :: 47 :: a :: rest) ∧
          authEndB a = false) ∨
       (splitScheme (redirectLocation abs e) = none ∧
          ∀ c, (redirectLocation abs e).head? = some c → isSlashB c = false)) ∧
      (∀ s r, splitScheme (redirectLocation abs e) = some (s, r) →
        abs = true ∧ redirectLocation abs e = locEncode e)) ∧
    (∀ (v : Vars) (t : Bytes), schemePrefix t = none →
      redirectTarget v t = redirectLocation false (expand (redirectVars v) t)) ∧
    (∀ (v : Vars) (t : Bytes) (sch : Option Bytes) (rest : Bytes), schemePrefix t = some (sch, rest) →
      redirectTarget v t = redirectLocation true (sch.getD (schemeOf v) ++ b!"://" ++
        authEncode (expand (redirectVars v) (authText rest).1) ++
        pathStart (expand (redirectVars v) (authText rest).2))) ∧
    (∀ (v : Vars) (t s r : Bytes), splitScheme (redirectTarget v t) = some (s, r) →
      ∃ a rest, r = 47 :: 47 :: (a ++ rest) ∧ a ≠ [] ∧ a.head? ≠ some 58 ∧
        (∀ x ∈ a, authBad x = false) ∧ (∀ x, rest.head? = some x → authEndB x = true)) ∧
    (∀ (v : Vars) (c : UInt8) (s a r : Bytes), isAlpha c = true →
      (∀ x ∈ c :: s, schemeByte x = true) → a ≠ [] → a.head? ≠ some 58 →
      (∀ x ∈ a, authBad x = false ∧ locByteOk x = true ∧ x ≠ 36) →
      (∀ x, r.head? = some x → authEndB x = true ∨ x = 36) →
      ∃ rest, redirectTarget v (c :: s ++ b!"://" ++ a ++ r) = c :: s ++ b!"://" ++ a ++ rest ∧
        ∀ x, rest.head? = some x → authEndB x = true) ∧
    (∀ (v : Vars) (t s rest : Bytes), redirectTextError t = none →
      schemePrefix t = some (some s, rest) → (leadingVar rest).1 = [] →
      ∃ loc, redirectTarget v t = s ++ b!"://" ++ (authText rest).1 ++ loc ∧
        ∀ x, loc.head? = some x → authEndB x = true) ∧
    (∀ (np : NPath) (q : Option Bytes) (s : Bytes) (rest : List Bytes),
      np.segs = s :: rest → s ≠ [] → 47 ∉ s → (∀ b, q = some b → ∀ c ∈ b, locByteOk c = true) →
      dirRedirect np q = withQuery (percentEncode (np.uri ++ [47])) q) ∧
    (∀ (h : HttpConf) (port : Nat) (tls : Bool) (sni : Option Bytes) (req : Request)
      (vars : Server → Vars) (users : Bytes → List (Bytes × Bytes)) (o : Bytes → Option Kind)
      (code : Nat) (ct body : Bytes) (ex : List (Bytes × Bytes)),
      (answerRequest h port tls sni req vars users).run o = .simple code ct body ex →
      ∀ fld ∈ ex, wireName fld.1 = b!"location" →
        (∃ abs e, fld.2 = redirectLocation abs e) ∨
        ∃ sv, selectServer h.servers port req.host = some sv ∧ ∃ np : NPath,
          (∃ k, ((effective h sv ((selectLocation sv.locations np.uri).getD defaultLocation)).errorPages.getD
            []).lookup k = some fld.2) ∨
          fld ∈ (effective h sv ((selectLocation sv.locations np.uri).getD defaultLocation)).addHeaders.getD
            []) ∧
    (∀ loc : Bytes, (∀ c ∈ loc, locByteOk c = true) → cleanValue loc = loc) ∧
    (∀ ds cfg w, elabConfig ds = .ok (cfg, w) →
      ∀ sv ∈ cfg.http.servers, ∀ t, serverNameRedirect sv = some t → sv.primaryName ≠ []) :=
  ⟨fun h sv req v np o c loc hr => Spec.route_redirect_origin h sv req v np o c loc hr,
    Spec.hopOf_redirect_location,
    fun abs e => ⟨(Spec.redirectLocation_shape abs e).1.1, (Spec.redirectLocation_shape abs e).1.2,
      (Spec.redirectLocation_shape abs e).2⟩,
    fun v t h => by unfold redirectTarget; rw [h],
    fun v t sch rest h => by unfold redirectTarget; rw [h],
    Spec.redirectTarget_authority, Spec.redirectTarget_written_host,
    fun v t s rest he hp hv => Spec.redirectTarget_accepted_host v t s rest he hp hv,
    Spec.dirRedirect_plain, Spec.answerRequest_locations, Spec.cleanValue_location,
    Spec.elabConfig_redirect_host⟩

/-! ## Access by client address -/

/-- **R39. `allow`/`deny` decide by the first matching rule, and a refused client gets 403 and
nothing of the location, also through internal redirects.** (a) The client is refused exactly
when the first rule of the list in force that matches it is a `deny`; no match lets it in. The
list in force is the nearest level's (`location`, else `server`, else `http`) as a whole: a level
with any rule replaces the inherited list. `allow`/`deny` each append one rule in text order and
take exactly one argument that parses as an address (else `nginx -t` fails). An IPv4-mapped IPv6
client is checked as IPv4 when the list has IPv4 rules or `all`, as in nginx. (b) For every
configuration, request, client address, credentials and file system: when no `return` answers
first and the location's rules refuse the client, the hop answers 403 before `auth_basic` and
without looking at any file; any content `serveRequest` hands out (file, listing, proxied response)
comes from a hop, for the request's own client, whose location lets the client in, whichever
index, `try_files` or `error_page` redirects lead there; the request's own location refusing the
client gives the 403 page when it has no `error_page 403`; and a `try_files` entry pointing into
another location that refuses the client is an internal redirect made without a `stat`, so the
answer is the same whether or not the file exists. (c) `deny all` with only `deny` rules before
it refuses every client. (d) `cidrMatch` is exactly "same first `len` bits": as bits, and as
equality after dropping the low `w - len` bits; parsed prefixes fit the address width.
The client checked is the request's `v.client`; the shell fills it in with `clientOf` of the TCP
peer of the accepted socket (R42d; reading the peer with `getPeerName` is trusted; behind a load
balancer that is the balancer), and `unknown` when the peer cannot be read, which only `all`
rules match (so `allow …; deny all;` refuses it). Not covered: an
`error_page` hop for some
other error that leads into a refusing location answers that first error's page (no recursive
`error_page`; nginx would answer 403 there), still without the location's content; with an
`error_page 403` the answer is that page's, as for any error (R29, R32); `satisfy`,
`limit_except` and `real_ip` stay refused. Vectors: `vector_parse_access`, `vector_cidr`,
`vector_access_decision`, `vector_access_config`, `vector_access_end_to_end`.
Source: nginx `ngx_http_access_module` (`allow`, `deny`), `ngx_ptocidr`; RFC 4291 §2.2, §2.5.5.2;
RFC 9110 §15.5.4; CWE-284. primary-spec -/
theorem R39_access :
    -- (a) the decision
    (∀ (eff : Settings) (c : ClientAddr),
      accessDenied eff c = true ↔
        ∃ pre r post, eff.access.getD [] = pre ++ r :: post ∧ r.allow = false ∧
          r.addr.matches (accessView (eff.access.getD []) c) = true ∧
          ∀ r' ∈ pre, r'.addr.matches (accessView (eff.access.getD []) c) = false) ∧
    (∀ (eff : Settings) (c : ClientAddr), eff.access = none → accessDenied eff c = false) ∧
    (∀ (h : HttpConf) (sv : Server) (l : Location),
      (effective h sv l).access = (l.s.access <|> sv.s.access <|> h.s.access)) ∧
    (∀ (rules : List AccessRule) (a : Nat),
      accessView rules (.v4 a) = .v4 a ∧ accessView rules .unknown = .unknown ∧
      accessView rules (.v6 a) =
        (if isV4Mapped a = true ∧ rules.any AccessRule.v4Side = true then .v4 (a % 2 ^ 32)
         else .v6 a)) ∧
    (∀ (d : Directive) (s s' : Settings),
      (elabSetting .allow d s = .ok s' ↔
        ∃ a r w, d.args = [a] ∧ d.block = none ∧ parseAccessAddr a = some (r, w) ∧
          s' = { s with access := some (s.access.getD [] ++ [⟨true, r⟩]) }) ∧
      (elabSetting .deny d s = .ok s' ↔
        ∃ a r w, d.args = [a] ∧ d.block = none ∧ parseAccessAddr a = some (r, w) ∧
          s' = { s with access := some (s.access.getD [] ++ [⟨false, r⟩]) })) ∧
    -- (b) routing: 403 first, no stat
    (∀ (h : HttpConf) (sv : Server) (req : Request) (v : Vars) (np : NPath)
      (users : Bytes → List (Bytes × Bytes)) (authz : Option Bytes),
      sv.ret = none →
      ((selectLocation sv.locations np.uri).getD defaultLocation).ret = none →
      accessDenied (effective h sv ((selectLocation sv.locations np.uri).getD defaultLocation))
        v.client = true →
      routeAuth h sv req v np users authz = .done (.error 403)) ∧
    -- (b) end to end: content only from a location that lets the client in
    (∀ (h : HttpConf) (port : Nat) (req : Request) (vars : Server → Vars)
      (users : Bytes → List (Bytes × Bytes)) (o : Bytes → Option Kind) (a : Action),
      ((serveRequest h port req vars users).run o).source = some a →
      a.isContent = true ∧ ∃ sv np' req' v', selectServer h.servers port req.host = some sv ∧
        v'.client = (vars sv).client ∧
        (routeAuth h sv req' v' np' users (header? req.headers b!"authorization")).run o = a ∧
        accessDenied (effective h sv ((selectLocation sv.locations np'.uri).getD defaultLocation))
          (vars sv).client = false) ∧
    -- (b) end to end: the request's own location refuses the client
    (∀ (h : HttpConf) (port : Nat) (req : Request) (vars : Server → Vars)
      (users : Bytes → List (Bytes × Bytes)) (o : Bytes → Option Kind) (sv : Server) (np : NPath),
      selectServer h.servers port req.host = some sv → normalizePath req.path = some np →
      sv.ret = none →
      ((selectLocation sv.locations np.uri).getD defaultLocation).ret = none →
      gateAt (vars sv).gates
        (effective h sv ((selectLocation sv.locations np.uri).getD defaultLocation)).limitAsk maxHops = .go →
      accessDenied (effective h sv ((selectLocation sv.locations np.uri).getD defaultLocation))
        (vars sv).client = true →
      (((effective h sv ((selectLocation sv.locations np.uri).getD defaultLocation)).errorPages.getD []).lookup 403) = none →
      (serveRequest h port req vars users).run o = errorFinal h 403 []) ∧
    -- (b) `try_files` into a refusing location: a redirect, the same for every file system
    (∀ (h : HttpConf) (sv : Server) (req : Request) (v : Vars) (np : NPath) (item r : Bytes)
      (rest : List Bytes) (np' : NPath) (base : Bytes) (segs : List Bytes) (o : Bytes → Option Kind),
      let l := (selectLocation sv.locations np.uri).getD defaultLocation
      sv.ret = none → l.ret = none → l.proxy = none →
      (req.method == b!"GET" || req.method == b!"HEAD") = true →
      l.tryFiles = some (item :: r :: rest) →
      normalizeDecoded (expand v item) = some np' →
      fsTarget l (effective h sv l) np' = some (base, segs) →
      (selectLocation sv.locations np'.uri).getD defaultLocation ≠ l →
      accessDenied (effective h sv ((selectLocation sv.locations np'.uri).getD defaultLocation))
        v.client = true →
      (route h sv req v np).run o = .internal np' none) ∧
    -- (c) `deny all`
    (∀ (eff : Settings) (pre post : List AccessRule) (c : ClientAddr),
      eff.access = some (pre ++ ⟨false, .all⟩ :: post) → (∀ r ∈ pre, r.allow = false) →
      accessDenied eff c = true) ∧
    -- (d) CIDR matching
    (∀ (w net len a : Nat), len ≤ w →
      (cidrMatch w net len a = true ↔ ∀ i, w - len ≤ i → i < w → a.testBit i = net.testBit i) ∧
      (a < 2 ^ w → net < 2 ^ w →
        (cidrMatch w net len a = true ↔ a / 2 ^ (w - len) = net / 2 ^ (w - len)))) ∧
    (∀ (n l a : Nat),
      (AccessAddr.v4 n l).matches (.v4 a) = cidrMatch 32 n l a ∧
      (AccessAddr.v6 n l).matches (.v6 a) = cidrMatch 128 n l a ∧
      (AccessAddr.v4 n l).matches (.v6 a) = false ∧ (AccessAddr.v6 n l).matches (.v4 a) = false) ∧
    (∀ (b : Bytes) (r : AccessAddr) (w : Bool), parseAccessAddr b = some (r, w) →
      (∀ n l, r = .v4 n l → l ≤ 32) ∧ (∀ n l, r = .v6 n l → l ≤ 128)) :=
  ⟨Spec.accessDenied_iff, Spec.accessDenied_none, Spec.effective_access, Spec.accessView_spec,
    fun d s s' => ⟨Spec.elabSetting_allow d s s', Spec.elabSetting_deny d s s'⟩,
    fun h sv req v np users authz hs hl ha =>
      Spec.routeAuth_access_denied h sv req v np users authz hs hl ha,
    fun h port req vars users o a hs => Spec.serveRequest_content_access h port req vars users o a hs,
    fun h port req vars users o sv np hsv hnp hs hl hg ha hep =>
      Spec.serveRequest_access_denied h port req vars users o sv np hsv hnp hs hl hg ha hep,
    fun h sv req v np item r rest np' base segs o hs hl hp hm htf hn hf hother hden =>
      Spec.route_tryFiles_denied h sv req v np item r rest np' base segs o hs hl hp hm htf hn hf
        hother hden,
    fun eff pre post c heq hpre => Spec.accessDenied_deny_all eff pre post heq hpre c,
    fun w net len a hl => ⟨Spec.cidrMatch_iff_bits w net len a hl,
      fun ha hn => Spec.cidrMatch_iff_div w net len a hl ha hn⟩,
    fun n l a => by
      obtain ⟨-, -, h1, h2, h3, h4, -, -⟩ := Spec.matches_spec n l a .unknown
      exact ⟨h1, h2, h3, h4⟩,
    Spec.parseAccessAddr_len⟩
/-! ## Reverse proxy manners (RFC 9110 §7.6, §15.2) -/

/-- **R35. The proxy does not forward to itself, announces itself, and keeps the hop rules.**
Plain words: a `proxy_pass` that points back at its own server would forward each request to
itself until connections run out. `nginx -t` refuses one that names, with the same port, one of
the server's own listen addresses, or a loopback/"any" address (127.0.0.0/8, `::1`, `localhost`,
`0.0.0.0`, `::`) when the server listens on every address (`proxyHitsListen`). Names that only
resolve to this machine at run time are caught at run time instead: every request sent upstream
carries this server's `Via` entry `viaValue minor pseudo` (`1.<minor> <pseudonym>`, the protocol
the request came in with and a pseudonym chosen at random when the server starts), after the
client's own `Via` fields; a request whose `Via` already names the pseudonym (`viaHas`) is not
forwarded (`proxyPlan` answers `loop`, sent as 508 Loop Detected), and the entry this server
adds is one that check recognises, so a loop stops at its second pass. `Via` is not added to
responses: a reverse proxy is a gateway, which MAY send it there (nginx does not). An `OPTIONS`
with `Max-Forwards: 0` is answered here (`options`, a 200), with `n+1` it is forwarded with
exactly one `Max-Forwards: n`, with an invalid or repeated value it is refused (400); other
methods are never answered or refused for it. `TRACE` is never proxied (routing answers 405, as
nginx does), so the `Max-Forwards` rule for TRACE holds vacuously. An interim (1xx) upstream
answer is never taken as the final one: it is a 1xx other than 101 (an upstream 101 is a 502),
relayed to an HTTP/1.1 client as its status line and relayable fields (`interimWire`), and not
at all to an HTTP/1.0 client.
Not covered: the pseudonym's randomness and that every worker process uses the same one (the
shell does both); a loop through another proxy that strips `Via`.
Vocabulary: `proxyPlan pseudo minor method host hs bodyLen look sets` – the proxy's decision for a
request received over HTTP/1.`minor` with fields `hs`, sent upstream as `method` with default
`Host` `host`, `proxy_set_header` entries `sets` and variables `look`; `maxForwards hs` – the
parsed `Max-Forwards` (`absent`, `bad`, `val n`); `selfProxy`/`proxyHitsListen` – a location's
upstream reaching one of its server's listeners; `interimWire minor code hs` – what the client
gets for an interim answer.
Source: RFC 9110 §7.6, §7.6.2, §7.6.3, §9.3.8, §15.2; nginx (TRACE is 405). primary-spec -/
theorem R35_proxy_manners :
    (∀ ds cfg w, elabConfig ds = .ok (cfg, w) →
      ∀ sv ∈ cfg.http.servers, ∀ l ∈ sv.locations, ∀ up, l.proxy = some up →
        ∀ li ∈ sv.listens, proxyHitsListen up li = false) ∧
    (∀ pseudo minor method host hs bodyLen look sets, viaHas pseudo hs = true →
      proxyPlan pseudo minor method host hs bodyLen look sets = .loop) ∧
    (∀ pseudo minor method host hs bodyLen look sets fs,
      proxyPlan pseudo minor method host hs bodyLen look sets = .forward fs →
      viaHas pseudo hs = false ∧
      fs.filter (fun f => wireName f.1 == b!"via") =
        (forwardable hs).filter (fun f => wireName f.1 == b!"via") ++
          [(b!"Via", viaValue minor pseudo)]) ∧
    (∀ pseudo minor (hs : List (Bytes × Bytes)) n, isToken pseudo = true →
      wireName n = b!"via" → (n, viaValue minor pseudo) ∈ hs → viaHas pseudo hs = true) ∧
    (∀ pseudo minor host hs bodyLen look sets, viaHas pseudo hs = false →
      (maxForwards hs = .val 0 →
        proxyPlan pseudo minor b!"OPTIONS" host hs bodyLen look sets = .options) ∧
      (maxForwards hs = .bad →
        proxyPlan pseudo minor b!"OPTIONS" host hs bodyLen look sets = .badMaxForwards) ∧
      (∀ n, maxForwards hs = .val (n + 1) →
        ∃ fs, proxyPlan pseudo minor b!"OPTIONS" host hs bodyLen look sets = .forward fs ∧
          fs.filter (fun f => wireName f.1 == b!"max-forwards") =
            [(b!"Max-Forwards", decDigits n)])) ∧
    (∀ pseudo minor method host hs bodyLen look sets, method ≠ b!"OPTIONS" →
      proxyPlan pseudo minor method host hs bodyLen look sets = .loop ∨
        ∃ fs, proxyPlan pseudo minor method host hs bodyLen look sets = .forward fs) ∧
    (∀ h sv req v np o up target, (route h sv req v np).run o = .proxy up target →
      req.method ≠ b!"TRACE") ∧
    (∀ head code hs, upstreamVerdict head = .interim code hs →
      100 ≤ code ∧ code < 200 ∧ code ≠ 101 ∧ parseUpstreamHead head = some (code, hs)) ∧
    (∀ minor code hs, interimWire 0 code hs = [] ∧
      (minor ≠ 0 → interimWire minor code hs = renderHead code (relayable hs) ∧
        ∀ f ∈ relayable hs,
          wireName f.1 ≠ b!"content-length" ∧ wireName f.1 ≠ b!"transfer-encoding")) :=
  ⟨Spec.elabConfig_no_self_proxy, Spec.proxyPlan_loop,
    fun pseudo minor method host hs bodyLen look sets fs h =>
      ⟨(Spec.proxyPlan_forward pseudo minor method host hs bodyLen look sets fs h).1,
        Spec.proxyPlan_via pseudo minor method host hs bodyLen look sets fs h⟩,
    fun pseudo minor hs n hp hn hm => Spec.viaHas_of_mem pseudo minor hp hs n hn hm,
    fun pseudo minor host hs bodyLen look sets hv =>
      ⟨Spec.proxyPlan_options_zero pseudo minor host hs bodyLen look sets hv,
        Spec.proxyPlan_options_bad pseudo minor host hs bodyLen look sets hv,
        fun n hm => Spec.proxyPlan_options_dec pseudo minor host hs bodyLen look sets n hv hm⟩,
    Spec.proxyPlan_other, Spec.route_proxy_not_trace, Spec.upstreamVerdict_interim,
    Spec.interimWire_spec⟩

/-- **R36. `proxy_set_header` removes or replaces exactly the fields it names, and the upstream
head stays unambiguous.** Plain words: the effective `proxy_set_header` entries of a location
(inherited as a whole from the nearest block that has any, as in nginx) are expanded with the
request's variables (`setValue look sets n` is the expanded value for field `n`, `look` the
variables: `$remote_addr`, `$host`, `$proxy_add_x_forwarded_for`, `$http_<name>`, …). For every
configuration, request and set of entries, when the request is forwarded: (a) a field set to an
empty value is absent from the upstream request, whatever the client sent
(`proxy_set_header Authorization "";` guarantees the client's credentials never reach the
upstream); (b) a field set to a non-empty value appears exactly once, with the expanded value,
replacing the client's; `Host` appears exactly once, the set value if it expands to a valid
authority (`hostOk`: reg-name or `[IPv6]`, optional port, RFC 9112 §3.2; the rule applied to
clients' `Host`), else the configured upstream's; (c) no field the proxy owns can be set (`proxySetRefused`:
`Content-Length`, `Transfer-Encoding`, `Connection`, `Upgrade`, `Keep-Alive`, `TE`, `Trailer`,
`Proxy-Connection`, `Expect`, `Via`, `Max-Forwards`; `nginx -t` refuses them too), so R31's
promises still hold: exactly one `Content-Length` as the body requires, no hop-by-hop field but
the proxy's own `Host`, `Connection: close` and `Content-Length`, and one line per field, so no
expanded value can split the request (values are cleaned by `renderField`, R18).
Not covered: that each variable expands to what nginx would put there beyond the vectors
(`vector_proxy_plan`); `$remote_addr` comes from the shell.
Source: nginx `proxy_set_header`; RFC 9110 §7.6.1; CWE-113, CWE-444. -/
theorem R36_proxy_set_header :
    (∀ pseudo minor method host hs bodyLen look sets fs n,
      proxyPlan pseudo minor method host hs bodyLen look sets = .forward fs →
      n ≠ b!"host" →
      (setValue look sets n = some [] → fs.filter (fun f => wireName f.1 == n) = []) ∧
      (∀ v, v ≠ [] → setValue look sets n = some v →
        ∃ name, wireName name = n ∧ fs.filter (fun f => wireName f.1 == n) = [(name, v)])) ∧
    (∀ look sets n v, setValue look sets n = some v → n ∉ proxySetRefused) ∧
    (∀ pseudo minor method host hs bodyLen look sets fs,
      proxyPlan pseudo minor method host hs bodyLen look sets = .forward fs →
      fs.filter (fun f => wireName f.1 == b!"host") =
        [(b!"Host", match setValue look sets b!"host" with
          | some v => if hostOk v then v else host
          | none => host)] ∧
      fs.filter (fun f => wireName f.1 == b!"content-length") =
        (if bodyLen > 0 || needsLength method then [(b!"Content-Length", decDigits bodyLen)] else []) ∧
      (∀ f ∈ fs, wireName f.1 ∈ hopByHop →
        f.1 = b!"Host" ∨ f = (b!"Connection", b!"close") ∨
          f = (b!"Content-Length", decDigits bodyLen))) ∧
    (∀ m t fs, (∀ c ∈ m ++ t, c ≠ 10) → (proxyHead m t fs).count 10 = fs.length + 2) :=
  ⟨fun pseudo minor method host hs bodyLen look sets fs n h hn =>
      ⟨fun he => Spec.proxyPlan_set_empty pseudo minor method host hs bodyLen look sets fs n hn he h,
        fun v hv hs' => Spec.proxyPlan_set_value pseudo minor method host hs bodyLen look sets fs n v
          hn hv hs' h⟩,
    Spec.setValue_not_refused,
    fun pseudo minor method host hs bodyLen look sets fs h =>
      ⟨Spec.proxyPlan_host pseudo minor method host hs bodyLen look sets fs h,
        Spec.proxyPlan_cl pseudo minor method host hs bodyLen look sets fs h,
        Spec.proxyPlan_no_hop pseudo minor method host hs bodyLen look sets fs h⟩,
    Spec.proxyHead_lf⟩
/-! ## RFC 9110 / RFC 9112 MUSTs decided by the pure layer -/

/-- **R40a. Only origin-form and absolute-form (`http://`, `https://`) targets are accepted, and
an absolute URI must name a host.** Every accepted request's target starts with `/`, or is an
`http://` or `https://` URI (scheme in any letter case) whose authority is non-empty and shaped
like a host with an optional port, and that authority is the request's host (the `Host` field is
then ignored). Authority-form, asterisk-form and other schemes are never accepted. (An `https://`
target is accepted as RFC 9112 §3.2.2 requires; one received without TLS is answered 421, R38.)
An origin-form target may start with `//` (`GET //evil.com/x` is the path `/evil.com/x`, R3);
it never names a host, and R33 keeps it from becoming one in a `Location`.
Not covered: whether an absolute URI's authority names this server (it is routed by
`server_name` like a `Host`).
Source: RFC 9110 §4.2.1, §4.2.2, §7.1; RFC 9112 §3.2, §3.2.2. -/
theorem R40a_request_targets :
    ∀ (head : Bytes) (r : Request), parseRequest head = .ok r →
      r.target.head? = some 47 ∨
        (∃ n, ((n = 7 ∧ isPrefixB b!"http://" (lowerB r.target) = true) ∨
            (n = 8 ∧ isPrefixB b!"https://" (lowerB r.target) = true)) ∧
          (splitAuthority (r.target.drop n)).1 ≠ [] ∧
          hostOk (splitAuthority (r.target.drop n)).1 = true ∧
          r.host = some (hostName (splitAuthority (r.target.drop n)).1)) :=
  fun head r h => Spec.parseRequest_target_forms head r h

/-- **R40b. Received fields are parsed as RFC 9110 says.** A request head is never processed
beyond `maxHead` (32 KiB): the server stops waiting for a head once it holds more without one,
every head it parses ends within it, and the answer to a longer one is 414 when the request line
itself is too long, else 431 (`tooLargeCode`, R38). Every stored field
value, in a request or an upstream response, is trimmed of surrounding spaces and tabs. A list
value `e₁,…,eₙ` (`joinWith [44] es`) is read as exactly its elements with their OWS trimmed, and
replacing it by any list with the same non-blank elements in the same order (empty elements added
or removed anywhere) changes neither keep-alive (`Connection`) nor gzip (`Accept-Encoding`). An
upstream response head with a space or tab before a field's colon, or an obs-folded line, is
refused (502) instead of being forwarded.
Not covered: list fields other than `Connection` and `Accept-Encoding`.
Source: RFC 9110 §5.4, §5.5, §5.6.1.2; RFC 9112 §5.1, §5.2. -/
theorem R40b_received_fields :
    (∀ buf k mb,
      (∀ s, frame buf k mb = .needHead s → buf.size ≤ maxHead) ∧
      (∀ req hs he bs be, frame buf k mb = .ready req hs he bs be → he ≤ maxHead) ∧
      (∀ code hs he, frame buf k mb = .bad code hs he → he ≤ maxHead) ∧
      (∀ req hs he bs, frame buf k mb = .chunked req hs he bs → he ≤ maxHead) ∧
      (tooLargeCode buf = 414 ∨ tooLargeCode buf = 431)) ∧
    (∀ head r, parseRequest head = .ok r → ∀ f ∈ r.headers,
      (∀ c, f.2.head? = some c → isWS c = false) ∧ (∀ c, f.2.getLast? = some c → isWS c = false)) ∧
    (∀ head code hs, parseUpstreamHead head = some (code, hs) → ∀ f ∈ hs,
      (∀ c, f.2.head? = some c → isWS c = false) ∧ (∀ c, f.2.getLast? = some c → isWS c = false)) ∧
    (∀ es : List Bytes, es ≠ [] → (∀ e ∈ es, 44 ∉ e) →
      (splitOnByte 44 (joinWith [44] es)).map trimWS = es.map trimWS) ∧
    (∀ (r : Request) pre post n (es es' : List Bytes), es ≠ [] → es' ≠ [] →
      (∀ e ∈ es ++ es', 44 ∉ e) →
      es.filter (fun e => trimWS e != []) = es'.filter (fun e => trimWS e != []) →
      { r with headers := pre ++ (n, joinWith [44] es) :: post }.keepAlive =
        { r with headers := pre ++ (n, joinWith [44] es') :: post }.keepAlive ∧
      acceptsGzip (pre ++ (n, joinWith [44] es) :: post) =
        acceptsGzip (pre ++ (n, joinWith [44] es') :: post)) ∧
    (∀ head line rest, headLines head = line :: rest →
      (∃ l ∈ rest, (∃ c, l.head? = some c ∧ isWS c = true) ∨
        (∃ c, (splitFirst 58 l).1.getLast? = some c ∧ isWS c = true)) →
      upstreamVerdict head = .bad ∧ upstreamErrorCode .bad = 502) :=
  ⟨Spec.frame_head_bounded, Spec.parseRequest_values_trimmed, Spec.parseUpstreamHead_values_trimmed,
    Spec.list_elements_read,
    fun r pre post n es es' h1 h2 h3 h4 =>
      ⟨Spec.keepAlive_ignores_empty r pre post n es es' h1 h2 h3 h4,
        Spec.acceptsGzip_ignores_empty pre post n es es' h1 h2 h3 h4⟩,
    fun head line rest hl hw => (Spec.upstream_ws_refused head line rest hl hw).2⟩

/-- **R40c. Generated heads follow the grammar.** Every response head starts with `HTTP/1.1`, a
space, the code, a space (also with no reason phrase), the reason and CRLF; each field line is
the name's `tchar`s, `:`, one space, the value and CRLF (no whitespace before the colon); the byte
after the status line is never a space or tab. A HEAD request for a file gets the status and
fields a GET gets (the same `Content-Length`, a range included: a 206 head for a satisfiable
`Range`, as nginx sends) and no body; a 304 for a file has no
`Content-Length` and no body. A file answer without `add_header` names no field twice. The list
fields the server writes (`Allow`, `Vary`, `Connection`) have no empty elements. `Server` is the
bare product name. The `Basic` challenge is `Basic realm="…"`: one parameter, no whitespace around
`=`, its realm a well-formed quoted-string from which a recipient reads back the configured realm
(quotes and control bytes removed); a backslash is sent as a quoted-pair (it used to escape the
closing quote).
Not covered: `add_header` (operator text, which may repeat a generated field, as in nginx), the
field set of in-memory answers beyond R18/R19 (a configured `return 401`, which would have no
challenge, is refused by `nginx -t`, R72).
Source: RFC 9110 §5.3, §5.6.1.1, §5.6.3, §6.2, §8.6, §10.1.5, §11.2, §11.5; RFC 9112 §2.2, §4. -/
theorem R40c_generated_heads :
    (∀ code hs, renderHead code hs =
      b!"HTTP/1.1 " ++ decDigits code ++ [32] ++ reason code ++ [13, 10] ++
        hs.flatMap renderField ++ [13, 10]) ∧
    (∀ f : Bytes × Bytes, renderField f = cleanName f.1 ++ [58, 32] ++ cleanValue f.2 ++ [13, 10] ∧
      ∀ c ∈ cleanName f.1, isTChar c = true ∧ isWS c = false) ∧
    (∀ code hs, ∀ c, ((renderHead code hs).drop (statusLine code).length).head? = some c →
      isWS c = false) ∧
    (∀ types (req : Request) path size mtime now eff err,
      filePlan types { req with method := b!"HEAD" } path size mtime now eff err =
        match filePlan types { req with method := b!"GET" } path size mtime now eff err with
        | .plain st hs _ => .plain st hs none
        | .gzip l hd _ => .gzip l hd false
        | .page c ex => .page c ex
        | .multipart m sz hs ps _ => .multipart m sz hs ps false) ∧
    (∀ types req path size mtime now (eff : Settings) hs body,
      (∀ e ∈ eff.addHeaders.getD [], wireName e.1 ≠ b!"content-length") →
      filePlan types req path size mtime now eff none = .plain 304 hs body →
      hs.filter (fun f => wireName f.1 == b!"content-length") = [] ∧ body = none) ∧
    (∀ types req path size mtime now (eff : Settings) tokens date keep,
      eff.addHeaders.getD [] = [] →
      (∀ st hs b, filePlan types req path size mtime now eff none = .plain st hs b →
        ((baseHeaders tokens date ++ hs ++ [connHeader keep]).map (fun f => wireName f.1)).Nodup) ∧
      (∀ l hd sb, filePlan types req path size mtime now eff none = .gzip l hd sb → ∀ z,
        ((baseHeaders tokens date ++ hd z ++ [connHeader keep]).map (fun f => wireName f.1)).Nodup)) ∧
    ((∀ code, ∀ f ∈ allowFor code, f.2 = b!"GET, HEAD") ∧
      (∀ eff code, ∀ f ∈ errorExtraHeaders eff code, f.1 = b!"Allow" → f.2 = b!"GET, HEAD") ∧
      (∀ mime size mtime z vary, ∀ f ∈ gzipHeaders mime size mtime z vary,
        f.1 = b!"Vary" → f.2 = b!"Accept-Encoding") ∧
      (∀ keep, (connHeader keep).2 = b!"keep-alive" ∨ (connHeader keep).2 = b!"close") ∧
      (∀ v ∈ [b!"GET, HEAD", b!"Accept-Encoding", b!"keep-alive", b!"close"],
        ∀ e ∈ splitOnByte 44 v, trimWS e ≠ [])) ∧
    (∀ tokens date, (serverName tokens = b!"leannginx" ∨ serverName tokens = b!"leannginx/0.1.0") ∧
      baseHeaders tokens date = [(b!"Server", serverName tokens), (b!"Date", date)]) ∧
    (∀ (eff : Settings) realm, eff.authBasic = some (some realm) →
      authChallenge eff =
        [(b!"WWW-Authenticate", b!"Basic realm=" ++ [34] ++ realmQuoted realm ++ [34])] ∧
      qsBody (realmQuoted realm) = true ∧
      qsUnescape (realmQuoted realm) = realm.filter (fun c => c != 34 && fieldByteOk c)) :=
  ⟨Spec.renderHead_status_line, Spec.renderField_shape, Spec.renderHead_no_ws_after_start,
    fun types req path size mtime now eff err =>
      Spec.filePlan_head types req path size mtime now eff err,
    fun types req path size mtime now eff hs body hadd h =>
      Spec.filePlan_304_no_length types req path size mtime now eff hs body hadd h,
    fun types req path size mtime now eff tokens date keep hadd =>
      Spec.filePlan_fields_distinct types req path size mtime now eff tokens date keep hadd,
    Spec.generated_lists_no_empty, Spec.serverName_product, Spec.authChallenge_quoted⟩

/-- **R40d. The proxy forwards and relays fields unchanged, and speaks HTTP/1.1 in origin form.**
Towards the upstream, about what the shell sends (`proxyHead method target fs`, then the body,
for `proxyPlan … = .forward fs`; `Main.proxyRequest`): the request line is
`method SP target SP HTTP/1.1` (RFC 9112 §2.3: its own version) and is followed directly by
`Host`, the only `Host` line; exactly
one `Connection: close`; exactly one `Content-Length`, equal to the body's length, when there is
a body or the method is POST/PUT/PATCH (none otherwise), and no `Transfer-Encoding`; every client
field that is not hop-by-hop, not named in the client's `Connection`, not named by a
`proxy_set_header` entry (the RFC's "unless configured"; `setValue look sets x = none`), not
`Via` (the proxy appends its own entry after the client's, R35) and not `Max-Forwards` on an
`OPTIONS` (decremented, R35) — so unrecognized fields, `Authorization` and the conditional
fields — is forwarded with the same lines, values and order; the target starts with `/` (origin
form, also across internal redirects and `error_page`), given a `proxy_pass` URI part that
starts with `/`, as every parsed one does. Back towards the client: every upstream field the
proxy does not hide and that the upstream does not name in `Connection` (`Allow`,
`WWW-Authenticate`, `Vary`, …) is relayed with the same lines in the same order, followed only by
the location's `add_header` lines of that name (none for statuses `add_header` does not apply to,
such as 401 and 405); the proxy's own fields (`Server`, `Date`, `Content-Length`, `Connection`)
never repeat a relayed one, and there is exactly one `Date`, the proxy's, unless `add_header`
adds one.
That the shell writes `proxyHead` of `proxyPlan`'s fields and the body unchanged, once, and never
retries is R45 (over the model); the `Date` value is the shell's clock (trusted).
Source: RFC 9110 §5.1, §5.3, §6.2, §6.6.1, §7.1, §7.6.1, §8.6, §10.2.1, §11.6.1, §11.6.2,
§12.5.5, §13.2.1; RFC 9112 §2.2, §3.2, §3.2.1, §6.1, §9.3. -/
theorem R40d_proxy_fields :
    (∀ m t fs, proxyHead m t fs =
      m ++ [32] ++ t ++ b!" HTTP/1.1" ++ [13, 10] ++ fs.flatMap renderField ++ [13, 10]) ∧
    (∀ pseudo minor m host hs n look sets fs t,
      proxyPlan pseudo minor m host hs n look sets = .forward fs →
      (∃ rest, proxyHead m t fs = upstreamLine m t ++ b!"Host: " ++ rest) ∧
      (fs.filter (fun f => wireName f.1 == b!"host")).length = 1 ∧
      fs.filter (fun f => wireName f.1 == b!"connection") = [(b!"Connection", b!"close")] ∧
      fs.filter (fun f => wireName f.1 == b!"content-length") =
        (if n > 0 || needsLength m then [(b!"Content-Length", decDigits n)] else []) ∧
      fs.filter (fun f => wireName f.1 == b!"transfer-encoding") = [] ∧
      ∀ x, x ∉ hopByHop → x ∉ connTokens hs → setValue look sets x = none → x ≠ b!"via" →
        (x ≠ b!"max-forwards" ∨ m ≠ b!"OPTIONS") →
        fs.filter (fun f => wireName f.1 == x) = hs.filter (fun f => wireName f.1 == x)) ∧
    (∀ h port req vars users o up t m fwd adds sets pv,
      (serveRequest h port req vars users).run o = .proxy up t m fwd adds sets pv →
      (∀ u, up.uri = some u → u.head? = some 47) → t.head? = some 47) ∧
    (∀ s up, parseUpstream s = .ok up → ∀ u, up.uri = some u → u.head? = some 47) ∧
    (∀ tokens date code hs fr adds keep x, x ∉ hiddenUpstream → x ∉ connTokens hs →
      (clientFields (baseHeaders tokens date) code hs fr adds keep).filter
          (fun f => wireName f.1 == x) =
        hs.filter (fun f => wireName f.1 == x) ++
          (addFor adds code).filter (fun f => wireName f.1 == x) ∧
      (code ∉ addHeaderCodes →
        (clientFields (baseHeaders tokens date) code hs fr adds keep).filter
          (fun f => wireName f.1 == x) = hs.filter (fun f => wireName f.1 == x))) ∧
    (∀ hs, ∀ f ∈ relayable hs,
      wireName f.1 ∉ [b!"server", b!"date", b!"content-length", b!"connection"]) ∧
    (∀ tokens date code hs fr (adds : List (Bytes × Bytes)) keep,
      (∀ e ∈ adds, wireName e.1 ≠ b!"date") →
      (clientFields (baseHeaders tokens date) code hs fr adds keep).filter
        (fun f => wireName f.1 == b!"date") = [(b!"Date", date)]) :=
  ⟨Spec.proxyHead_request_line,
    fun pseudo minor m host hs n look sets fs t h =>
      ⟨Spec.proxyHead_host_first pseudo minor m host hs n look sets fs t h,
        by rw [Spec.proxyPlan_host pseudo minor m host hs n look sets fs h]; rfl,
        Spec.proxyPlan_connection pseudo minor m host hs n look sets fs h,
        Spec.proxyPlan_cl pseudo minor m host hs n look sets fs h,
        Spec.proxyPlan_no_te pseudo minor m host hs n look sets fs h,
        fun x h1 h2 h3 h4 h5 => Spec.proxyPlan_forwarded pseudo minor m host hs n look sets fs x
          h1 h2 h3 h4 h5 h⟩,
    fun h port req vars users o up t m fwd adds sets pv hr hu =>
      Spec.serveRequest_proxy_origin h port req vars users o up t m fwd adds sets pv hr hu,
    fun s up h => Spec.parseUpstream_uri_rooted s up h,
    fun tokens date code hs fr adds keep x h1 h2 =>
      ⟨Spec.clientFields_relayed tokens date code hs fr adds keep x h1 h2,
        fun hc => Spec.clientFields_relayed_exact tokens date code hs fr adds keep x h1 h2 hc⟩,
    Spec.relayable_disjoint_generated,
    fun tokens date code hs fr adds keep hadd =>
      Spec.clientFields_date tokens date code hs fr adds keep hadd⟩
/-! ## Chunked request bodies (RFC 9112 §6.1, §6.3, §7.1) -/

/-- **R34. A chunked request body ends exactly where the grammar says, and the proxy forwards it
with its length.** A request may be chunked only on HTTP/1.1, with `chunked` as its one coding
and no `Content-Length`; `Transfer-Encoding` on HTTP/1.0 or with `Content-Length`, chunked not
last or twice is 400, another coding before chunked is 501, and each closes the connection. The
head of a chunked request is framed as any other (R30) and the request is what the head parses
to; it stays the same whatever bytes follow the head (chunks, extensions, trailer section, next
requests), so no trailer field is ever one of its fields or changes it. The decoder is strict and exact: every well-formed chunked body (sizes of 1–16 hex
digits, extensions and trailer fields per the grammar, every line ending in CR LF) is read whole,
whatever follows it, and decodes to its chunks' data, extensions and trailer ignored (complete);
whatever it accepts is such a body, so a bare LF, a bare CR, a malformed size, extension or
trailer line is refused (sound); two well-formed bodies that start the same stream are the same
bytes, so its end is the only one the grammar allows (CWE-444); it never looks past that end,
and a refusal stays a refusal whatever follows. The body limit (`client_max_body_size`) holds
at every point, counting the declared size of the chunk being read before its data arrives
(413). Reading piece by piece gives what reading the whole stream gives. Towards the upstream
(HTTP/1.0), the decoded body is sent with exactly one `Content-Length`, its length, and no
`Transfer-Encoding`, in the fields the shell sends (`proxyPlan`'s; `proxy_set_header` cannot set
either field); an HTTP/1.0 upstream response that carries `Transfer-Encoding` is refused
(502), not decoded. The shell's loop (`Main.readChunked`) feeds the pieces through `chunkNext`
and continues with the rest it gives: R42a proves the request's wire ends where the decoder
says over any pieces, R42b its bounds and deadlines; upstream chunked bodies are decoded by the
same decoder (R42c). Bodies are held in memory (at most `maxBodyBuffered`).
Source: RFC 9112 §6.1, §6.3, §7.1, §7.1.1, §7.1.2; RFC 9110 §5.6.1; nginx `client_max_body_size`,
"client sent unknown Transfer-Encoding"; CWE-444. primary-spec -/
theorem R34_chunked_requests :
    (∀ head r, parseRequest head = .ok r → r.chunked = true →
      r.minor = 1 ∧ headerVals r.headers b!"content-length" = [] ∧
        teCodings r.headers = [b!"chunked"] ∧ r.contentLength = 0) ∧
    (∀ minor hs, headerVals hs b!"transfer-encoding" ≠ [] →
      (minor = 0 ∨ headerVals hs b!"content-length" ≠ [] ∨
        (teCodings hs).getLast? ≠ some b!"chunked") → bodyFraming minor hs = .error 400) ∧
    (∀ minor hs e, bodyFraming minor hs = .error e → (e = 400 ∨ e = 501) ∧ e ∈ closesStream) ∧
    (∀ buf k mb req hs he bs, frame buf k mb = .chunked req hs he bs →
      let l := buf.data.toList
      l = l.take hs ++ l.extract hs he ++ l.extract he bs ++ l.drop bs ∧
      (l.extract he bs = [10, 10] ∨ l.extract he bs = [10, 13, 10]) ∧
      parseRequest (l.extract hs he) = .ok req ∧ req.chunked = true ∧ bs ≤ buf.size) ∧
    (∀ buf k mb req hs he bs, frame buf k mb = .chunked req hs he bs →
      ∀ d, frame (buf.extract 0 bs ++ d) k mb = .chunked req hs he bs) ∧
    (∀ limit cs zs x tr rest, chunkedOk cs zs x tr = true →
      chunkFeed limit .start 0 (chunkedWire cs zs x tr ++ rest) =
        (if (cs.flatMap Chunk.data).length ≤ limit then .done (chunkedWire cs zs x tr).length
         else .tooBig, cs.flatMap Chunk.data)) ∧
    (∀ limit l body used, chunkFeed limit .start 0 l = (.done used, body) →
      used ≤ l.length ∧ body.length ≤ limit ∧
        ∃ cs zs x tr, chunkedOk cs zs x tr = true ∧ l.take used = chunkedWire cs zs x tr ∧
          body = cs.flatMap Chunk.data) ∧
    (∀ cs₁ zs₁ x₁ tr₁ cs₂ zs₂ x₂ tr₂ (r₁ r₂ : Bytes),
      chunkedOk cs₁ zs₁ x₁ tr₁ = true → chunkedOk cs₂ zs₂ x₂ tr₂ = true →
      chunkedWire cs₁ zs₁ x₁ tr₁ ++ r₁ = chunkedWire cs₂ zs₂ x₂ tr₂ ++ r₂ →
      chunkedWire cs₁ zs₁ x₁ tr₁ = chunkedWire cs₂ zs₂ x₂ tr₂ ∧
        cs₁.flatMap Chunk.data = cs₂.flatMap Chunk.data) ∧
    (∀ limit st total l body used, chunkFeed limit st total l = (.done used, body) →
      ∀ r, chunkFeed limit st total (l.take used ++ r) = (.done used, body)) ∧
    (∀ limit st total l, (chunkFeed limit st total l).1 = .bad →
      ∀ r, (chunkFeed limit st total (l ++ r)).1 = .bad) ∧
    (∀ limit st total l st' total' out, chunkFeed limit st total l = (.more st' total', out) →
      total' = total + out.length ∧ total' + st'.pending ≤ limit) ∧
    (∀ limit st total a b st' total' o₁, chunkFeed limit st total a = (.more st' total', o₁) →
      chunkFeed limit st total (a ++ b) =
        ((chunkFeed limit st' total' b).1.after a.length, o₁ ++ (chunkFeed limit st' total' b).2)) ∧
    (∀ pseudo minor m host hs n look sets fs,
      proxyPlan pseudo minor m host hs n look sets = .forward fs →
      fs.filter (fun f => wireName f.1 == b!"transfer-encoding") = [] ∧
      fs.filter (fun f => wireName f.1 == b!"content-length") =
        if n > 0 || needsLength m then [(b!"Content-Length", decDigits n)] else []) ∧
    (∀ head code hs, isPrefixB b!"HTTP/1.0" head = true →
      parseUpstreamHead head = some (code, hs) → 200 ≤ code →
      headerVals hs b!"transfer-encoding" ≠ [] → upstreamVerdict head = .bad) :=
  ⟨fun head r h hc => Spec.parseRequest_chunked head r h hc,
    fun minor hs hte hor => by
      rcases hor with hm | hcl | hlast
      · exact (Spec.bodyFraming_refusals minor hs).1 hte hm
      · exact (Spec.bodyFraming_refusals minor hs).2.1 hte hcl
      · exact (Spec.bodyFraming_refusals minor hs).2.2.1 hte hlast,
    fun minor hs e he => (Spec.bodyFraming_refusals minor hs).2.2.2 e he,
    fun buf k mb req hs he bs h =>
      let f := Spec.frame_chunked buf k mb req hs he bs h
      ⟨f.1, f.2.2.1, f.2.2.2.1, f.2.2.2.2.1, f.2.2.2.2.2.1⟩,
    fun buf k mb req hs he bs h d => Spec.frame_chunked_prefix buf k mb req hs he bs h d,
    fun limit cs zs x tr rest h => Spec.chunkFeed_complete limit cs zs x tr h rest,
    fun limit l body used h => Spec.chunkFeed_sound limit l body used h,
    fun cs₁ zs₁ x₁ tr₁ cs₂ zs₂ x₂ tr₂ r₁ r₂ h₁ h₂ he =>
      Spec.chunked_unique cs₁ zs₁ x₁ tr₁ cs₂ zs₂ x₂ tr₂ r₁ r₂ h₁ h₂ he,
    fun limit st total l body used h r => Spec.chunkFeed_no_lookahead limit st total l body used h r,
    fun limit st total l h r => Spec.chunkFeed_bad_final limit st total l h r,
    fun limit st total l st' total' out h => (Spec.chunkFeed_limit limit st total l).1 st' total' out h,
    fun limit st total a b st' total' o₁ h => Spec.chunkFeed_append limit st total a b st' total' o₁ h,
    fun pseudo minor m host hs n look sets fs h =>
      ⟨Spec.proxyPlan_no_te pseudo minor m host hs n look sets fs h,
        Spec.proxyPlan_cl pseudo minor m host hs n look sets fs h⟩,
    fun head code hs h10 hp hc hte => Spec.upstreamVerdict_http10_te head code hs h10 hp hc hte⟩
/-! ## Conditional requests (RFC 9110 §13) -/

/-- **R37. Preconditions are evaluated in the order RFC 9110 §13.2.2 gives.** For a file, the
server's answer (`fileAnswer`) is exactly the RFC's algorithm written out step by step
(`rfcFileAnswer`), for every request, size, entity tag and modification time: an unsatisfiable
range on a GET is 416 before any precondition (§13.2.1: preconditions are ignored when the answer
without them would not be 2xx); `If-Match` (strong comparison, `*` holds), or without it a valid
`If-Unmodified-Since` (the file not modified after the date), failing is 412; then
`If-None-Match` (weak comparison, `*` matches) matching is 304 for GET and HEAD and 412 otherwise;
without it, for GET and HEAD, a valid `If-Modified-Since` the file was not modified after is 304;
then `If-Range` decides whether the range is sent: it holds for an entity tag strongly equal to
the file's, or for an HTTP-date equal to the `Last-Modified` time when that time is a strong
validator, at least one second before the response's `Date` (§13.1.5, §8.8.2.2); a file modified
in the current second never satisfies a date `If-Range`, so the whole file is sent. Dates are read in all three HTTP-date formats,
and every date the server writes reads back as its instant. The status of a file response is this
answer's. A 304 carries the `Last-Modified`, entity tag, `Vary` and `add_header` fields its 200
carries: the weak tag,
and `Vary: Accept-Encoding` under `gzip_vary on`, when the 200 would be compressed. A `return`
text or listing answered 200 has no validators: an `If-Match` without `*` is 412,
`If-None-Match: *` is 304 for GET and HEAD (412 otherwise), the date fields are ignored, and
everything else is answered as before.
Not covered: proxied answers are not evaluated (they are forwarded, §13.2.1); answers other than
200 ignore preconditions; entity-tag lists are split at every comma, so a tag that contains a
comma never matches; `If-Modified-Since` is the RFC's "not modified since" (nginx's
`if_modified_since before`), not nginx's default exact comparison.
Source: RFC 9110 §5.6.7, §8.8.3.2, §13.1.1–§13.1.5, §13.2.1, §13.2.2, §15.4.5. primary-spec -/
theorem R37_preconditions :
    (∀ (req : Request) (size : Nat) (tag : Bytes) (lm now : Int),
      fileAnswer req size tag lm now = rfcFileAnswer req size tag lm now) ∧
    (∀ t : Int, 0 ≤ t → t < 253402300800 → parseHttpDate (httpDate t) = some t) ∧
    parseHttpDate b!"Sun, 06 Nov 1994 08:49:37 GMT" = some 784111777 ∧
    parseHttpDate b!"Sunday, 06-Nov-94 08:49:37 GMT" = some 784111777 ∧
    parseHttpDate b!"Sun Nov  6 08:49:37 1994" = some 784111777 ∧
    (∀ (req : Request) (mime : Bytes) (size : Nat) (mtime now : Int) (tag : Bytes),
      (fileResponse req mime size mtime now tag).status =
        match fileAnswer req size tag (lastModified mtime now) now with
        | .whole => 200 | .part _ _ => 206 | .multi _ => 206 | .unsat => 416 | .notModified => 304
        | .failed => 412) ∧
    (∀ (types : List (Bytes × Bytes)) (req : Request) (path : Bytes) (size : Nat) (mtime now : Int)
      (eff : Settings) (hs : List (Bytes × Bytes)) (body : Option (Nat × Nat)),
      filePlan types req path size mtime now eff none = .plain 304 hs body →
      ∃ mime, let gz := gzipApplies eff req mime size
        body = none ∧
        fileAnswer req size (fileTag (gz || sameSecond mtime now) size mtime) (lastModified mtime now) now = .notModified ∧
        (b!"ETag", fileTag (gz || sameSecond mtime now) size mtime) ∈ hs ∧
        (b!"Last-Modified", httpDate (lastModified mtime now)) ∈ hs ∧
        (∀ f ∈ fileVary gz (eff.gzipVary.getD false), f ∈ hs) ∧
        ∀ f ∈ addFor (eff.addHeaders.getD []) 200, f ∈ hs) ∧
    (∀ (size : Nat) (mtime : Int) (vary : Bool),
      fileTag true size mtime = weakEtag (etag size mtime) ∧ fileTag false size mtime = etag size mtime ∧
      fileVary false vary = [] ∧ (fileVary true vary = [(b!"Vary", b!"Accept-Encoding")] ↔ vary = true)) ∧
    (∀ (m : Bytes) (hs : List (Bytes × Bytes)),
      preconditions m hs none none =
        if (match header? hs b!"if-match" with
            | some v => (tagList v).contains b!"*" | none => true) = false then .failed
        else if (match header? hs b!"if-none-match" with
            | some v => (tagList v).contains b!"*" | none => false) then
          (if m == b!"GET" || m == b!"HEAD" then .notModified else .failed)
        else .proceed) ∧
    (∀ (h : HttpConf) (req : Request),
      (∀ ct body ex, condFinal h req (.simple 200 ct body ex) =
        match condOutcome req with
        | .proceed => .simple 200 ct body ex
        | .notModified => .simple 304 ct [] ex
        | .failed => errorFinal h 412 []) ∧
      (∀ dir uri ex, condFinal h req (.listing dir uri 200 ex) =
        match condOutcome req with
        | .proceed => .listing dir uri 200 ex
        | .notModified => .simple 304 b!"text/html" [] ex
        | .failed => errorFinal h 412 []) ∧
      (∀ p size mtime eff err, condFinal h req (.file p size mtime eff err) = .file p size mtime eff err) ∧
      (∀ code ct body ex, code ≠ 200 →
        condFinal h req (.simple code ct body ex) = .simple code ct body ex)) :=
  ⟨Spec.fileAnswer_rfc, fun t h0 h1 => Spec.parseHttpDate_httpDate t h0 h1,
    Spec.vector_http_date_formats.1, Spec.vector_http_date_formats.2.1,
    Spec.vector_http_date_formats.2.2.1, Spec.fileResponse_status,
    fun types req path size mtime now eff hs body h =>
      Spec.filePlan_304 types req path size mtime now eff hs body h,
    Spec.fileTag_fileVary, Spec.preconditions_none, Spec.condFinal_spec⟩

/-! ## HTTPS names, and small framing rules -/

/-- **R38. The certificate's server answers, or the answer is 421; and four small rules.** On a
TLS connection, when the server whose certificate was sent (the one the SNI name selects, or the
port's default without SNI; the shell picks the certificate with the same `certServer`, or the
first certificate among the servers on the port when that server has none, always among the
servers of the connection's local address, R24) is not the server the request's host selects, the answer is 421 Misdirected Request, whatever the file system
says; an `https://` target on a connection without TLS is 421 too. Plain HTTP is otherwise
answered exactly as before (`serveRequest`, with the preconditions of R37). Every
`Last-Modified` a file answer carries is `lastModified mtime now`: the file's time, or the
response time if that is in the future, never later than `now` (the shell uses one clock reading
for `now` and `Date`). A 205 carries `Content-Length: 0` and no content. `Range` is only for GET
and HEAD (a HEAD gets the head a GET gets, R40c): any other method gets the whole file. A head over
`maxHead` is answered 414 exactly when its request line has no line feed within its first
`maxTarget + 1` bytes (the target is what is too long), else 431 (the shell answers `frame`'s
`tooLarge` with `tooLargeCode`). Absolute-form `https://` targets are accepted like `http://`
ones, their authority (up to the first `/` or `?`) being the host; an empty path is `/`.
`nginx -t` refuses a configuration in which two `listen`s on the same address and port disagree on
`ssl`: the shell opens one socket per address and port, so a plain server is never reached over
TLS with another server's certificate (the re-review's 200-instead-of-421), and every server on a
TLS socket has an `ssl` listen and so its own certificate (the shell refuses to start otherwise).
Not covered: the certificate's server and the host's are compared as servers, so two names of one
server never conflict, and a certificate is assumed to cover its server's names (the
configuration's job); a request without a host (HTTP/1.0 without `Host`) is never 421; an
`http://` target over TLS is served.
Source: RFC 9110 §7.4, §8.8.2.1, §14.2, §15.3.6, §15.5.20; RFC 9112 §3, §3.2.2. primary-spec -/
theorem R38_misdirected_and_small :
    (∀ (h : HttpConf) (port : Nat) (sni : Option Bytes) (host : Bytes) (req : Request)
      (vars : Server → Vars) (users : Bytes → List (Bytes × Bytes)) (o : Bytes → Option Kind),
      req.host = some host →
      (certServer h.servers port sni).map (·.idx) ≠ (selectServer h.servers port (some host)).map (·.idx) →
      (answerRequest h port true sni req vars users).run o = errorFinal h 421 []) ∧
    (∀ (h : HttpConf) (port : Nat) (sni : Option Bytes) (host : Bytes) (req : Request)
      (vars : Server → Vars) (users : Bytes → List (Bytes × Bytes)) (o : Bytes → Option Kind),
      req.host = some host →
      (certServer h.servers port sni).map (·.idx) = (selectServer h.servers port (some host)).map (·.idx) →
      (answerRequest h port true sni req vars users).run o =
        condFinal h req ((serveRequest h port req vars users).run o)) ∧
    (∀ (h : HttpConf) (port : Nat) (sni : Option Bytes) (req : Request)
      (vars : Server → Vars) (users : Bytes → List (Bytes × Bytes)) (o : Bytes → Option Kind),
      isPrefixB b!"https://" (lowerB req.target) = true →
      (answerRequest h port false sni req vars users).run o = errorFinal h 421 []) ∧
    (∀ (h : HttpConf) (port : Nat) (sni : Option Bytes) (req : Request) (vars : Server → Vars)
      (users : Bytes → List (Bytes × Bytes)) (o : Bytes → Option Kind),
      isPrefixB b!"https://" (lowerB req.target) = false →
      (answerRequest h port false sni req vars users).run o =
        condFinal h req ((serveRequest h port req vars users).run o)) ∧
    (∀ (req : Request) (mime : Bytes) (size : Nat) (mtime now : Int) (tag v : Bytes),
      (b!"Last-Modified", v) ∈ (fileResponse req mime size mtime now tag).headers →
      v = httpDate (lastModified mtime now)) ∧
    (∀ mtime now : Int, lastModified mtime now ≤ now ∧ (mtime ≤ now → lastModified mtime now = mtime)) ∧
    (∀ head pre ct body post, simpleWire head 205 pre ct body post =
      renderHead 205 (pre ++ [(b!"Content-Length", b!"0")] ++ post)) ∧
    (∀ (req : Request) (size : Nat), req.method ≠ b!"GET" → req.method ≠ b!"HEAD" →
      rangeFor req size = .full) ∧
    (∀ buf : ByteArray, (tooLargeCode buf = 414 ∨ tooLargeCode buf = 431) ∧
      (tooLargeCode buf = 414 ↔ ∀ j, skipNL buf 0 ≤ j → j ≤ skipNL buf 0 + maxTarget →
        j < buf.size ∧ buf.get! j ≠ 10)) ∧
    (∀ r, absoluteRest (b!"http://" ++ r) = some r ∧ absoluteRest (b!"https://" ++ r) = some r) ∧
    (∀ t rest, t.length ≤ maxTarget → t.all targetByteOk = true → t.head? ≠ some 47 →
      absoluteRest t = some rest → hostOk (splitAuthority rest).1 = true →
      ∃ p q, parseTarget t = .ok (some (hostName (splitAuthority rest).1), p, q)) ∧
    (parseRequest b!"GET https://a.example/x?y HTTP/1.1\r\nHost: b.example").toOption.map
      (fun r => (r.host, r.path, r.originTarget)) = some (some b!"a.example", b!"/x", b!"/x?y") ∧
    (∀ (ds : List Directive) (cfg : Config) (w : List String), elabConfig ds = .ok (cfg, w) →
      ∀ s ∈ cfg.http.servers, ∀ s' ∈ cfg.http.servers, ∀ l ∈ s.listens, ∀ l' ∈ s'.listens,
        l.addr = l'.addr → l.port = l'.port → l.ssl = l'.ssl) :=
  ⟨fun h port sni host req vars users o hh hd =>
      Spec.answerRequest_misdirected h port true sni req vars users
        (Spec.misdirected_tls h.servers port sni host req hh hd) o,
    fun h port sni host req vars users o hh hs =>
      Spec.answerRequest_tls_same h port sni host req vars users hh hs o,
    fun h port sni req vars users o ht =>
      Spec.answerRequest_misdirected h port false sni req vars users
        (Spec.misdirected_https_plain h.servers port sni req ht) o,
    fun h port sni req vars users o ht => Spec.answerRequest_plain h port sni req vars users ht o,
    fun req mime size mtime now tag v hv => Spec.fileResponse_lastModified req mime size mtime now tag v hv,
    Spec.lastModified_le, Spec.simpleWire_205, fun req size h h' => Spec.rangeFor_get req size h h', Spec.tooLargeCode_spec,
    Spec.absoluteRest_schemes, Spec.parseTarget_absolute, Spec.vector_https_absolute_form.1,
    fun ds cfg w h => Spec.elabConfig_ssl_consistent ds cfg w h⟩

/-! ## Request lines refused at once; 405 or 501 -/

/-- **R41. An unusable request line is refused as soon as it is complete, with the answer the
whole head would get; a method a file location does not know is 501.** If the first line of a
head is refused on its own (`requestLineError`: not `method SP target SP version`, such as
HTTP/0.9's version-less `GET /path`; a method that is not a token; a version or target that does
not parse), every head that begins with that line is refused with the same status, whatever
follows it, and no head the parser accepts begins with such a line. The shell asks `earlyReject`
while the head is incomplete, and it answers only for a first line that has arrived whole, with
that line's status: so such a client is answered at once and not when `client_header_timeout`
runs out. In a server without `return`, a location with neither `return` nor `proxy_pass`
answers a method other than GET and HEAD with 405 when it is one of the nine standard methods
(`knownMethod`) and with 501 otherwise; method names are case-sensitive (`get` is 501).
The version is `parseVersion` exactly: `HTTP/1.0` (minor 0) and `HTTP/1.1` … `HTTP/1.9` (minor
1: RFC 9110 §2.5, a higher minor version is treated as the highest supported), nothing else.
Not covered: that the bytes `earlyReject` reads are the bytes `frame` would later parse is not
proved for the buffer (it is proved for the line and any continuation, as lists of bytes).
Source: RFC 9110 §2.5, §9.1, §15.5.6, §15.6.2; RFC 9112 §2.3, §3. primary-spec -/
theorem R41_request_line_and_method :
    (∀ (line rest : Bytes) (e : Nat), (10 : UInt8) ∉ line →
      requestLineError (stripCR line) = some e → parseRequest (line ++ 10 :: rest) = .error e) ∧
    (∀ (head : Bytes) (r : Request) (line : Bytes) (rest : List Bytes),
      headLines head = line :: rest → parseRequest head = .ok r → requestLineError line = none) ∧
    (∀ (buf : ByteArray) (code s e : Nat), earlyReject buf = some (code, s, e) →
      s = skipNL buf 0 ∧ e = lineEnd buf s ∧ e < buf.size ∧
      requestLineError (stripCR (buf.extract s e).data.toList) = some code) ∧
    requestLineError b!"GET /health" = some 400 ∧
    (∀ (h : HttpConf) (sv : Server) (req : Request) (v : Vars) (np : NPath)
      (o : Bytes → Option Kind), sv.ret = none →
      ((selectLocation sv.locations np.uri).getD defaultLocation).ret = none →
      ((selectLocation sv.locations np.uri).getD defaultLocation).proxy = none →
      req.method ≠ b!"GET" → req.method ≠ b!"HEAD" →
      (route h sv req v np).run o = .error (if knownMethod req.method then 405 else 501)) ∧
    (∀ m : Bytes, knownMethod m = true ↔
      m = b!"GET" ∨ m = b!"HEAD" ∨ m = b!"POST" ∨ m = b!"PUT" ∨ m = b!"DELETE" ∨
      m = b!"CONNECT" ∨ m = b!"OPTIONS" ∨ m = b!"TRACE" ∨ m = b!"PATCH") ∧
    (∀ (v : Bytes) (m : Nat), parseVersion v = .ok m ↔
      (v = b!"HTTP/1.0" ∧ m = 0) ∨
      (∃ d, isDigit d = true ∧ d ≠ 48 ∧ v = b!"HTTP/1." ++ [d] ∧ m = 1)) :=
  ⟨Spec.requestLineError_any_rest, Spec.parseRequest_ok_requestLine, Spec.earlyReject_spec,
    Spec.vector_requestLineError.1, Spec.route_method_status, Spec.knownMethod_iff,
    Spec.parseVersion_ok⟩


/-! ## The IO shell's loops and inputs (RFC 9112 §6.3, §9.3) -/

/-- **R42a. No request smuggling: every request the connection loop answers is exactly the next
bytes of the stream, and the next request starts right after its body.** `Main.connLoop` only does
I/O around `connStep`, which decides every position (the shell reads while it says `readHead` or
`readBody`, answers `serve` and continues with exactly its `rest`, reads a chunked body with
`chunkNext` and continues with the rest that gives, and sends `refuse` and closes). Whatever bytes a
client sends on one connection, the requests answered while the connection stays open are, in
order, consecutive wires of the stream (`pipeline`, `PipelineWire`): each is empty-line bytes, a
head that parses to the request (R1), its empty line, and its body as its own framing delimits it
— exactly `Content-Length` bytes, which are the body the answer gets, or a well-formed chunked
encoding (R34), whose data is the body — so the next request is never read from where the body
starts or from inside it. The same holds step by step: an answered request is the bytes before
`rest`; a chunked body read over any pieces ends where the grammar says and the loop continues
with what follows; a pending `Content-Length` body is waited for and then the same request is
answered with the body ending exactly where it said. Scanning only the newly read bytes gives the
same step, and the invariant that makes it so holds after every read. Conflicting framing is
refused: a head with a well-formed request line and field lines that carries both
`Transfer-Encoding` and `Content-Length`, or two different `Content-Length` values, is 400, and
when the first empty line of the buffer ends a head that `parseRequest` refuses, the loop refuses
with that status; every refusal has a status in `closesStream` and the connection is closed (the
step has no rest to continue with).
That the shell's loops (`Shell.connLoop`, `readStep`, `readBody`, `readChunked`) do the I/O the
step says and start every request at position 0 is R43 (over the model of the effects).
Source: RFC 9112 §2.2, §6.1, §6.3, §9.3.2; CWE-444 (request smuggling). primary-spec -/
theorem R42a_connection_loop :
    (∀ mb n buf, PipelineWire (pipeline mb n buf).1 buf.data.toList (pipeline mb n buf).2.data.toList) ∧
    (∀ buf k mb req line body rest, connStep buf k mb = .serve req line body rest →
      ∃ w, buf.data.toList = w ++ rest.data.toList ∧ RequestWire req body.data.toList w) ∧
    (∀ buf k mb req line piece ps body rest, connStep buf k mb = .chunked req line piece →
      chunkLoop mb .start 0 (piece :: ps) = some (body, rest) →
      ∃ j w, buf.data.toList ++ (ps.take j).flatMap (·.data.toList) = w ++ rest.data.toList ∧
        RequestWire req body w) ∧
    (∀ buf d k mb req need, NoEndBefore buf k → connStep buf k mb = .readBody req need →
      need ≤ (buf ++ d).size →
      ∃ line, connStep (buf ++ d) 0 mb =
        .serve req line ((buf ++ d).extract (need - req.contentLength) need)
          ((buf ++ d).extract need (buf ++ d).size)) ∧
    (∀ buf k mb, NoEndBefore buf k → connStep buf k mb = connStep buf 0 mb) ∧
    (∀ buf d k mb k', NoEndBefore buf k → connStep buf k mb = .readHead k' →
      NoEndBefore (buf ++ d) k') ∧
    (∀ head line rest m t v minor x fields, headLines head = line :: rest →
      splitOnByte 32 line = [m, t, v] → isToken m = true → parseVersion v = .ok minor →
      parseTarget (dropFragment t) = .ok x → parseFields rest = some fields →
      ((headerVals fields b!"transfer-encoding" ≠ [] ∧ headerVals fields b!"content-length" ≠ []) ∨
        (∃ a b, a ∈ headerVals fields b!"content-length" ∧
          b ∈ headerVals fields b!"content-length" ∧ a ≠ b)) →
      parseRequest head = .error 400) ∧
    (∀ buf k mb he bs c, findHeadEndFrom buf (max (skipNL buf 0) k) = some (he, bs) →
      he ≤ maxHead → parseRequest (buf.extract (skipNL buf 0) he).data.toList = .error c →
      connStep buf k mb = .refuse c false none (firstLine (buf.extract (skipNL buf 0) he))) ∧
    (∀ buf k mb code ho req line, connStep buf k mb = .refuse code ho req line →
      code ∈ closesStream) :=
  ⟨Spec.pipeline_sound,
    fun buf k mb req line body rest h => Spec.connStep_serve_wire buf k mb req line body rest h,
    fun buf k mb req line piece ps body rest h hl =>
      Spec.connStep_chunked_wire buf k mb req line piece h ps body rest hl,
    fun buf d k mb req need hk h hn => Spec.connStep_readBody_append buf d k mb req need hk h hn,
    fun buf k mb hk => Spec.connStep_incremental buf k mb hk,
    fun buf d k mb k' hk h =>
      Spec.frame_needHead_append buf d k mb k' hk (Spec.connStep_readHead_inv buf k mb k' h).1,
    fun head line rest m t v minor x fields hl hs hm hv ht hf hc =>
      Spec.parseRequest_conflict_400 head line rest m t v minor x fields hl hs hm hv ht hf hc,
    fun buf k mb he bs c hf hle hp => Spec.connStep_bad buf k mb he bs c hf hle hp,
    fun buf k mb code ho req line h => Spec.connStep_refuse_closes buf k mb code ho req line h⟩

/-- **R42b. The connection loop's resources are bounded.** Before each read of a request head the
buffer holds at most `maxHead` (32 KiB) bytes (one read adds at most 64 KiB); a pending
`Content-Length` body is read only up to `bodyStart + Content-Length`, at most `maxHead + 3` plus
`client_max_body_size`; an answered body is exactly `Content-Length` bytes, within the limit; a
chunked body's decoded bytes plus the declared size of the chunk being read stay within the limit
at every piece (R34); bodies are held in memory, so `client_max_body_size 0` means 64 MiB
(`bodyLimit`). The upstream's response head is at most `maxHead`, and the bytes held while waiting
for it too. Deadlines: a request head must arrive whole within 60 s (`client_header_timeout`) on
a new connection and within `keepalive_timeout` on a kept-alive one (`headTimeoutMs`), each read
of a body within 60 s (`client_body_timeout`), each write within 60 s (`send_timeout`), and the
upstream's head and each read of its body within 60 s (`proxy_read_timeout`).
Trusted (not proved): that the shell's sweeper enforces these deadlines (it cancels overdue reads
and aborts overdue writes once a second) and that `worker_connections` caps connections.
Source: nginx `client_header_timeout`, `client_body_timeout`, `send_timeout`,
`keepalive_timeout`, `client_max_body_size`, `proxy_read_timeout`; CWE-400. -/
theorem R42b_resource_bounds :
    (∀ buf k mb k', connStep buf k mb = .readHead k' → buf.size ≤ maxHead) ∧
    (∀ buf k mb req need, connStep buf k mb = .readBody req need →
      buf.size < need ∧ need ≤ maxHead + 3 + mb ∧ req.contentLength ≤ mb) ∧
    (∀ buf k mb req line body rest, connStep buf k mb = .serve req line body rest →
      body.size = req.contentLength ∧ req.contentLength ≤ mb) ∧
    (∀ limit st total piece st' t' out, chunkNext limit st total piece = (.more st' t', out) →
      t' + st'.pending ≤ limit) ∧
    (∀ h : HttpConf, bodyLimit h ≤ max maxBodyBuffered (h.s.maxBody.getD 0) ∧
      (h.s.maxBody = none → bodyLimit h = 1048576) ∧ (h.s.maxBody = some 0 → bodyLimit h = maxBodyBuffered)) ∧
    (∀ buf k h rest, upHeadStep buf k = .head h rest → h.size ≤ maxHead) ∧
    (∀ buf k k', upHeadStep buf k = .more k' → buf.size ≤ maxHead) ∧
    maxHead = 32768 ∧ maxBodyBuffered = 67108864 ∧
    (∀ h : HttpConf, headTimeoutMs h true = 60000 ∧ headTimeoutMs h false = h.keepaliveTimeout * 1000) ∧
    clientBodyTimeoutMs = 60000 ∧ sendTimeoutMs = 60000 ∧ upstreamTimeoutMs = 60000 :=
  ⟨fun buf k mb => (Spec.conn_bounds buf k mb {}).1,
    fun buf k mb => (Spec.conn_bounds buf k mb {}).2.1,
    fun buf k mb => (Spec.conn_bounds buf k mb {}).2.2.1,
    (Spec.conn_bounds .empty 0 0 {}).2.2.2.1,
    Spec.bodyLimit_spec,
    fun buf k h rest hs => by
      obtain ⟨_, _, _, hle, _⟩ := (Spec.upHeadStep_spec buf k).1 h rest hs
      exact hle,
    fun buf k k' hs => ((Spec.upHeadStep_spec buf k).2 k' hs).1,
    rfl, rfl, fun h => ⟨rfl, rfl⟩, rfl, rfl, rfl⟩

/-- **R42c. A proxied response cannot desynchronise the client connection.** The upstream's
response head ends at its first empty line (`upHeadStep`, the same search as for requests;
scanning only new bytes finds the same end): the bytes read are the head, the empty line, and the
rest, where the body starts. Its body is relayed by `RelaySt.feed` (`Main.relayLoop` only moves
the bytes, `RelaySt.run` over the pieces read): a body of known length sends exactly its first `n`
bytes, whatever reads they arrive in, and is complete exactly when all `n` came; a chunked body is
decoded by the strict decoder of request bodies (R34), so it finishes only on a well-formed
encoding and then the client got exactly its data, and every well-formed encoding finishes,
whatever follows it (nothing after its last chunk is sent); a close-delimited body sends
everything and is never complete. The client connection is kept only when the response's head
said where its body ends and the body sent ends there: no body was sent and none was announced
(204/304/1xx framing, or HEAD), or the head said `Content-Length: n` (R31) and exactly `n` bytes were
sent. A short, malformed, chunked or close-delimited relay closes the client connection, so no
upstream bytes are ever read by the client as the start of the next response.
That the shell's relay (`Shell.relayLoop`) sends what `RelaySt.feed` says and stops when the state
is not `waiting`, and relays every interim head before the final one, is R45 (over the model).
Source: RFC 9112 §6.3, §7.1; CWE-444. primary-spec -/
theorem R42c_proxy_relay :
    (∀ buf k h rest, upHeadStep buf k = .head h rest →
      ∃ sep, buf.data.toList = h.data.toList ++ sep ++ rest.data.toList ∧
        (sep = [10, 10] ∨ sep = [10, 13, 10]) ∧ h.size ≤ maxHead ∧
        ∀ j, k ≤ j → j < h.size → headEndAt buf j = none) ∧
    (∀ buf d k, (∀ j, j < k → headEndAt buf j = none) →
      upHeadStep buf k = upHeadStep buf 0 ∧
      (∀ k', upHeadStep buf k = .more k' → ∀ j, j < k' → headEndAt (buf ++ d) j = none)) ∧
    (∀ ps n, 0 < n →
      (RelaySt.run (.counted n) ps).2 = (ps.flatMap (·.data.toList)).take n ∧
      ((RelaySt.run (.counted n) ps).1 = .finished ↔ n ≤ (ps.flatMap (·.data.toList)).length)) ∧
    (∀ ps sent, RelaySt.run (.chunks .start) ps = (.finished, sent) →
      ∃ cs zs x tr rest, chunkedOk cs zs x tr = true ∧
        ps.flatMap (·.data.toList) = chunkedWire cs zs x tr ++ rest ∧ sent = cs.flatMap Chunk.data) ∧
    (∀ ps cs zs x tr rest, chunkedOk cs zs x tr = true →
      ps.flatMap (·.data.toList) = chunkedWire cs zs x tr ++ rest →
      RelaySt.run (.chunks .start) ps = (.finished, cs.flatMap Chunk.data)) ∧
    (∀ ps, RelaySt.run .toClose ps = (.toClose, ps.flatMap (·.data.toList)) ∧
      RelaySt.run .finished ps = (.finished, [])) ∧
    (∀ head fr ps ka req code,
      keepAfter ka req code
        (fr.delimited && (RelaySt.run (RelaySt.start (relayMode head fr)) ps).1.complete) = true →
      ((fr = .none ∨ head = true) ∧ (RelaySt.run (RelaySt.start (relayMode head fr)) ps).2 = []) ∨
      (∃ n, fr = .length n ∧ head = false ∧
        (RelaySt.run (RelaySt.start (relayMode head fr)) ps).2 = (ps.flatMap (·.data.toList)).take n ∧
        (RelaySt.run (RelaySt.start (relayMode head fr)) ps).2.length = n)) :=
  ⟨fun buf k => (Spec.upHeadStep_spec buf k).1,
    fun buf d k hk => Spec.upHeadStep_incremental buf d k hk,
    Spec.relay_counted_run,
    fun ps => (Spec.relay_chunks_run ps).1,
    fun ps => (Spec.relay_chunks_run ps).2,
    Spec.relay_close_nothing,
    fun head fr ps ka req code hk => Spec.relay_keep_framed head fr ps ka req code hk⟩

/-- **R42d. What the shell takes from outside reaches the proofs through named functions.** The
client address `allow`/`deny` check (R39) is `clientOf` of the socket's peer address
(`getPeerName`; `unknown` when the socket cannot say, which only `all` rules match): IPv4 as a
32-bit and IPv6 as a 128-bit number, most significant byte first; it has no request input, so
`X-Forwarded-For`, `X-Real-IP` or `Forwarded` cannot change it. The request's variables are
`requestVars`: `$server_name` is the chosen server's primary name from the configuration (R25),
`$request_uri` the request's `originTarget`, `$remote_addr` the peer's text and the client the
peer's address, the same for every request on the connection; `serveRequest` answers with them
for the server it selected, and every hop (whose `routeAuth` runs `allow`/`deny` and
`auth_basic`) keeps the client, `$server_name` and `$request_uri`. The users of a location are
`usersFor (userTable files)` at its `auth_basic_user_file` path: exactly the entries `parseUsers`
reads from that file's bytes, in file order (a line break splits a file into the entries before
and after it), so R16's "first entry wins" is the file's first line for the user; a file that
could not be read has no entries, and no credentials pass. The TLS identity a handshake uses is
`pickIdentityBy`'s: `certServer`'s own when it has one, otherwise the first server on the port
that has one; either way a server listening on that port. The shell runs it among the servers of
the connection's local address only (`pickIdentityAt`, R76), so the identity is that of a server in
`localServers` with a `listen` on the port that names the connection's address or every address.
Trusted (not proved): that the shell reads each file whole as bytes (`readBinFile`), passes the
configured path unchanged, and takes the peer address from the accepted socket.
Source: nginx `allow`, `auth_basic_user_file`, `$server_name`, `ssl_certificate`; RFC 7617;
CWE-290, CWE-287. primary-spec -/
theorem R42d_shell_inputs :
    (∀ a : Std.Net.SocketAddressV4,
      clientOf (.v4 a) = .v4 (digitsVal 256 (a.addr.octets.toList.map (·.toNat)))) ∧
    (∀ a : Std.Net.SocketAddressV6,
      clientOf (.v6 a) = .v6 (digitsVal 65536 (a.addr.segments.toList.map (·.toNat)))) ∧
    clientOf (.v4 { addr := ⟨#v[127, 0, 0, 1]⟩, port := 8080 }) = .v4 0x7f000001 ∧
    (∀ port peer client scheme req sv,
      (requestVars port peer client scheme req sv).lookup b!"server_name" = some sv.primaryName ∧
      (requestVars port peer client scheme req sv).lookup b!"request_uri" = some req.originTarget ∧
      (requestVars port peer client scheme req sv).lookup b!"remote_addr" = some peer ∧
      ∀ req', (requestVars port peer client scheme req' sv).client = client) ∧
    (∀ (h : HttpConf) port req (vars : Server → Vars) users sv np,
      selectServer h.servers port req.host = some sv → normalizePath req.path = some np →
      serveRequest h port req vars users =
        serveLoop { h, sv, req, v0 := vars sv, port, users,
                    authz := header? req.headers b!"authorization" }
          maxHops np req.query req.method none) ∧
    (∀ (c : ServeCtx) np q m, c.hop np q m =
        routeAuth c.h c.sv { c.req with method := m, query := q } (c.vars np q m) np c.users c.authz ∧
      (c.vars np q m).client = c.v0.client ∧ (c.vars np q m).serverName = c.v0.serverName ∧
      (c.vars np q m).requestUri = c.v0.requestUri) ∧
    (∀ a b : Bytes, parseUsers (a ++ 10 :: b) = parseUsers a ++ parseUsers b) ∧
    (∀ files p, usersFor (userTable files) p = ((files.lookup p).map parseUsers).getD [] ∧
      (files.lookup p = none → ∀ authz, basicOk (usersFor (userTable files) p) authz = false)) ∧
    (∀ {α : Type} (ident : Server → Option α) servers port sni i,
      pickIdentityBy ident servers port sni = some i →
      ∃ sv ∈ serversOn servers port, ident sv = some i) ∧
    (∀ {α : Type} (ident : Server → Option α) servers port sni sv i,
      certServer servers port sni = some sv → ident sv = some i →
      pickIdentityBy ident servers port sni = some i) ∧
    (∀ {α : Type} (ident : Server → Option α) servers la port sni i,
      pickIdentityBy ident (localServers servers la port) port sni = some i →
      ∃ sv ∈ localServers servers la port, ident sv = some i ∧
        ∃ l ∈ sv.listens, l.port = port ∧ (l.onAddr la port = true ∨ l.onAny port = true)) :=
  ⟨Spec.clientOf_spec.1, Spec.clientOf_spec.2.1, Spec.clientOf_spec.2.2.1,
    fun port peer client scheme req sv =>
      let r := Spec.requestVars_spec port peer client scheme req sv
      ⟨r.1, r.2.1, r.2.2.1, fun req' => (r.2.2.2.2 req').1⟩,
    fun h port req vars users sv np hs hn => (Spec.serveRequest_vars h port req vars users sv np hs hn).1,
    fun c np q m => ⟨rfl, rfl, rfl, rfl⟩,
    Spec.parseUsers_append, Spec.usersFor_userTable,
    fun ident servers port sni i hp => (Spec.pickIdentityBy_spec ident servers port sni).2.2 i hp,
    fun ident servers port sni sv i hc hi => (Spec.pickIdentityBy_spec ident servers port sni).1 sv i hc hi,
    by
      intro α ident servers la port sni i hp
      obtain ⟨sv, hm, hi⟩ := (Spec.pickIdentityBy_spec ident _ port sni).2.2 i hp
      unfold serversOn at hm
      obtain ⟨hm1, hm2⟩ := List.mem_filter.mp hm
      obtain ⟨l, hl, hpl⟩ := List.any_eq_true.mp hm2
      obtain ⟨_, _, _, _, hls⟩ := Spec.localServers_mem servers la port sv hm1
      refine ⟨sv, hm1, hi, l, hl, by simpa using hpl, ?_⟩
      rcases (hls l hl).2 with h1 | ⟨h1, _⟩
      · exact Or.inl h1
      · exact Or.inr h1⟩

/-! ## The shell over a model of the world (R43–R45) -/

/-- **R43. A whole connection is answered as the proved functions decide, and is closed once,
last.** The server's connection code (`Shell.serveConn` and everything it calls: reading heads
and bodies, answering, files, the proxy, the relay, the access log) is generic over its effects;
the server runs it with the operating system's, and here it runs over a model in which the
client's bytes arrive in any pieces, every read may time out, see the peer close or fail, every
write may fail, every `stat` may answer anything (a stream of answers: the disk may change
between two questions), the clock may say anything and upstream connections may fail. In every
such world (`Sat`), and for every snapshot `S` of file and directory contents:
on a port without `ssl`, the connection never fails and what it does on the client's channel is a
`ConnTrace`: exchanges, each one reading exactly one request's wire (the bytes held before and the
bytes read are that request's `RequestWire` followed by what is held after, so pipelined requests
are answered one at a time, in order, RFC 9112 §9.3.2), answering it as `answerRequest` decides
(`Handled`: an in-memory answer is exactly `simpleWire` of it, `return 444` writes nothing, every
final head carries `Date`, `Server` and the server's `Connection` field, interim 1xx responses
never go to HTTP/1.0) with at most one upstream connection (`UpShape`); the connection goes on
only after a head that said `keep-alive`, which it says only when `keepalive_timeout` is not 0
and the request allows it (so after `Connection: close`, or an answer that says it, no further
request is read); it ends with exactly one close. A `100 Continue` is sent only for an HTTP/1.1
head that asked for one. On an `ssl` port the same holds on the TLS channel, with nothing on the
plain socket; a client speaking plain HTTP gets nginx's 400 page and the close; a failed
handshake is closed. Every `ConnTrace` is events that neither close the connection nor read
anything but data, then at most one read that did not return data (a timeout, the peer closing,
an error), then the close: nothing happens after the close, and a timeout closes at once.
Trusted (the effects' IO side, `Main.lean`): that `ioOps` and the links do what the model's
effects do: `recv` returns the next bytes, a timeout, the peer's close or an error; `send` writes
the bytes (or fails); `close` closes (TLS: LeanTLS's `close_notify` first); `stat`, `openFile`,
`readWhole`, `listDir` answer from the file system (`Main.statPath`); the clocks; `connect`.
Source: RFC 9112 §6.3, §9.3, §9.3.2, §9.6; RFC 9110 §6.6.1, §10.1.1, §15.2. primary-spec -/
theorem R43_whole_connection (S : Snap) (cx : Shell.Ctx) :
    Sat (Shell.serveConn (mops S) cx false clientLink mAccept)
      (fun r es => r = .ok () ∧ ConnTrace cx .client b!"http" none [] es) ∧
    Sat (Shell.serveConn (mops S) cx true clientLink mAccept)
      (fun r es => r = .ok () ∧
        ((∃ sni, ConnTrace cx .tls b!"https" sni [] es) ∨
         (∃ b, es = [.send .client b, .close .client] ∧ PlainOnTls cx b) ∨
         es = [.close .client])) ∧
    (∀ ch sc sni p es, ConnTrace cx ch sc sni p es →
      ∃ es' L, es = es' ++ L ++ [.close ch] ∧ Clean ch es' ∧
        (L = [] ∨ ∃ x, L = [.recv ch x] ∧ ∀ d, x ≠ .data d)) ∧
    (∀ q : Request, q.wants100Continue = true → q.minor = 1) :=
  ⟨Spec.sat_serveConn_plain S cx, Spec.sat_serveConn_tls S cx,
    fun _ _ _ _ _ h => Spec.connTrace_end h, Spec.wants100_only_http11⟩

/-- **R44. A file range is sent as it is on disk, and a multipart answer is built from the
file's bytes.** `sendFileRange` (what the server runs for a file answer, with the offset and
length `filePlan` chose, R20) of a file whose bytes are `d`: everything it writes goes to the
connection; the bytes written are a prefix of bytes `off` to `off + len` of the file (cut at its
end); and when it returns, it has written exactly those bytes and returns their number. Nothing
else is written, whatever the reads return. `readFileRange` returns exactly those bytes and
writes nothing. For a multipart answer (`FilePlan.multipart`, R50) the server runs
`sendMultipart`: it reads each part's bytes (`readParts`, as `readFileRange` reads them) and
either writes exactly one response — `renderHead 206` of the `Server`/`Date` fields, the
`Content-Type: multipart/byteranges; boundary=…` and `Content-Length` fields `multipartAnswer`
built from the parts' bytes of `d`, the plan's fields and `Connection`, then (unless HEAD) the
body `multipartAnswer` built from them — or, when those bytes cannot be framed (they do not have
the parts' lengths: the file is shorter than its `stat` said), does what its fallback does (the
server's: the whole file, the request without `Range`; if that fails the same way, 500).
Trusted: that `Main`'s file handle reads the file's bytes in order (`IO.FS.Handle.read`), and that
the file does not change while it is sent.
Source: RFC 9110 §14.4 (the 206 carries the range's bytes), §14.6, §15.3.7.2, §6.4. -/
theorem R44_file_bytes (S : Snap) (ch : Chan) (sc : Bytes) (sni : Option Bytes) (path : String)
    (off len : Nat) (d : ByteArray) (hd : S.files path = some d) (w : World) :
    (∃ es, (run (Shell.sendFileRange (mops S) (mLink ch sc sni) path off len) w).2.tr = w.tr ++ es ∧
      (∀ e ∈ es, ∃ b, e = .send ch b) ∧ txData ch es <+: (d.data.toList.drop off).take len ∧
      ∀ n, (run (Shell.sendFileRange (mops S) (mLink ch sc sni) path off len) w).1 = .ok n →
        txData ch es = (d.data.toList.drop off).take len ∧ n = min len (d.size - off)) ∧
    Sat (Shell.readFileRange (mops S) path off len)
      (fun r es => es = [] ∧ ∃ x, r = .ok x ∧ x.data.toList = (d.data.toList.drop off).take len) ∧
    (∀ cx req base mime fsize hs ps sendBody whole (W : Except IO.Error Shell.Out → List Ev → Prop),
      Sat whole W →
      Sat (Shell.sendMultipart (mops S) cx (mLink ch sc sni) req path base mime fsize hs ps sendBody whole)
        (fun r es =>
          (∃ seed k fs body,
            multipartAnswer seed mime fsize ps
              (ps.map fun p => (d.data.toList.drop p.1).take (p.2 + 1 - p.1)) = some (k, fs, body) ∧
            es = [.send ch (Shell.bytesOf (renderHead 206 (base ++ fs ++ hs ++
              [connHeader (keepAfter cx.http.keepaliveTimeout req 206 true)]) ++
              (if sendBody then body else [])))]) ∨
          (∃ seed, multipartAnswer seed mime fsize ps
              (ps.map fun p => (d.data.toList.drop p.1).take (p.2 + 1 - p.1)) = none ∧ W r es))) ∧
    (∀ cx req p size mtime eff err,
      Shell.sendFile (mops S) cx (mLink ch sc sni) req p size mtime eff err =
        Shell.sendFileAs (mops S) cx (mLink ch sc sni) req req p size mtime eff err
          (Shell.sendFileAs (mops S) cx (mLink ch sc sni) req (Shell.noRange req) p size mtime eff err
            (Shell.sendErrorPage (mops S) cx (mLink ch sc sni) (req.method == b!"HEAD") 500))) :=
  ⟨Spec.sendFileRange_bytes S ch sc sni path off len d hd w,
    Spec.sat_readFileRange_bytes S path off len d hd,
    fun cx req base mime fsize hs ps sendBody whole W hw =>
      Spec.sat_sendMultipart_bytes S ch sc sni cx req path base mime fsize hs ps sendBody whole W hw d hd,
    fun _ _ _ _ _ _ _ => rfl⟩

/-- **R45. The proxy writes what `proxyPlan` decides, once, and relays what `RelaySt` decides.**
For a proxied request (`proxyRequest`, over the model): the client gets one `Answered` response;
upstream there is nothing (a loop, a bad `Max-Forwards`, `OPTIONS` answered here), or exactly one
connection attempt: it failed (and the client got 502), or the request — `proxyHead` of the fields
`proxyPlan` chose, then the body — was written once, first, and the connection was closed last,
with only reads in between. No request is retried (RFC 9110 §9.2.2), and every upstream request
says `Connection: close` (R40d) and is the only one on its connection, which is closed after the
response (RFC 9112 §9.6). Once connected (`proxyOn`): the client gets the upstream's interim heads
(only on HTTP/1.1), then either nginx's 502/504 page after the upstream connection was closed (the
upstream failed, timed out, or sent an invalid or ambiguous head: no response of the upstream is
relayed, RFC 9112 §6.3), or one head built by `relayFields` from a final `upstreamVerdict` of
the bytes read, followed by exactly `relayRunE` of the bytes after that head, the pieces read and
the upstream's close if one was read: the content is relayed unchanged (only a chunked transfer
coding is removed, RFC 9110 §7.7), and when the client gets it re-chunked (`chunkOut`: HTTP/1.1,
not HEAD, an upstream body that is chunked or ends at the close; R48) every piece is one chunk and
the last chunk is written only in the step in which the upstream body became complete. The client
connection is kept only if the relay ended complete (`finished`) and the head said where the body
ends (R42c, RFC 9112 §6.3, §8).
Trusted: the effects, as in R43 (`connect` resolves and connects; IPv4 first).
Source: RFC 9110 §7.7, §9.2.2, §15.2, §15.5.20; RFC 9112 §6.3, §7.1, §8, §9.6. primary-spec -/
theorem R45_proxy_exchange (S : Snap) (cx : Shell.Ctx) (ch : Chan) (hc : ∀ i, ch ≠ .up i)
    (sc : Bytes) (sni : Option Bytes) :
    (∀ req body up target method adds sets vars,
      Sat (Shell.proxyRequest (mops S) cx (mLink ch sc sni) req body up target method adds sets vars)
        (ProxyTrace ch req.minor (cx.http.keepaliveTimeout != 0 && req.keepAlive)
          (proxyPlan cx.via req.minor method (upstreamHost up) req.headers body.size
            (proxyLookup req.headers vars up) sets) up
          (fun fields => reqBytes method target fields body))) ∧
    (∀ i req body up target method fields adds,
      Sat (Shell.proxyOn (mops S) cx (mLink ch sc sni) (mLink (.up i) b!"http" none) req body up
          target method fields adds)
        (ProxyOnTrace ch i (reqBytes method target fields body) (req.method == b!"HEAD") adds
          req.minor (cx.http.keepaliveTimeout != 0 && req.keepAlive))) :=
  ⟨fun req body up target method adds sets vars =>
      Spec.sat_proxyRequest S cx ch hc sc sni req body up target method adds sets vars,
    fun i req body up target method fields adds =>
      Spec.sat_proxyOn S cx ch hc sc sni i req body up target method fields adds⟩

/-! ## The configuration's text, as the server runs it (R46) -/

/-- **R46. `root`, `alias`, the user file and the location heads are what the text says, after
the `-p` prefix.** If `nginx -t` accepts a configuration, then in the configuration the server
runs (`absolutize pfx`, with `pfx` the `-p` prefix): the servers and their locations are the
`server` and `location` blocks, in text order; each location's modifier and URI are its head as
the nginx documentation describes it (`LocHeadText`: none = prefix, `=` exact, `^~` prefix that
stops the regex search, `~`/`~*` regex); its `alias` is the one written in its block, resolved
against the prefix (`resolveIn`: an absolute path is kept, any other is `pfx/path`); its
effective `root` is the one written nearest (location, else server, else `http`; `html` when none
is) resolved the same way; its `auth_basic_user_file` and `auth_basic` are the ones written
nearest, as text (the shell reads the user file `resolveIn confDir file`, R42d). The deployed
hackme.click configuration, elaborated and run with `-p /srv/hackme`, has exactly the locations,
realms, user files, roots and alias its text shows (`vector_hackme_config`).
Trusted: that the shell computes the prefix from `-p` and the working directory (`Main.main`,
`absPath`), expands `include` (R27's file IO), and reads the user files.
Source: nginx documentation, `location`, `root`, `alias`, `auth_basic_user_file`, command-line
`-p`; CWE-284. -/
theorem R46_config_paths (pfx : Bytes) :
    (∀ ds cfg w, elabConfig ds = .ok (cfg, w) →
      ∃ hd hb, httpDirs ds = [hd] ∧ hd.block = some hb ∧
        Forall2 (fun sd sv => ∃ sb, sd.block = some sb ∧
            (effective (absolutize pfx cfg).http sv defaultLocation).root =
              some (resolveIn pfx ((argOf b!"root" sb <|> argOf b!"root" hb).getD defaultRoot)) ∧
            (effective (absolutize pfx cfg).http sv defaultLocation).authUserFile =
              (argOf b!"auth_basic_user_file" sb <|> argOf b!"auth_basic_user_file" hb) ∧
            (effective (absolutize pfx cfg).http sv defaultLocation).authBasic =
              (authOf sb <|> authOf hb) ∧
            Forall2 (fun ld l => ∃ lb, ld.block = some lb ∧ LocHeadText ld.args l.kind l.uri ∧
                (effective (absolutize pfx cfg).http sv l).root = some (resolveIn pfx
                  ((argOf b!"root" lb <|> (argOf b!"root" sb <|> argOf b!"root" hb)).getD
                    defaultRoot)) ∧
                (effective (absolutize pfx cfg).http sv l).authUserFile =
                  (argOf b!"auth_basic_user_file" lb <|>
                    (argOf b!"auth_basic_user_file" sb <|> argOf b!"auth_basic_user_file" hb)) ∧
                (effective (absolutize pfx cfg).http sv l).authBasic =
                  (authOf lb <|> (authOf sb <|> authOf hb)) ∧
                l.alias = (resolveIn pfx ·) <$> argOf b!"alias" lb)
              (locDirs sb) sv.locations)
          (serverDirs hb) (absolutize pfx cfg).http.servers) ∧
    (∀ dir p : Bytes, (p.head? = some 47 → resolveIn dir p = p) ∧
      (p.head? ≠ some 47 → resolveIn dir p = dir ++ [47] ++ p)) ∧
    (cfgOf hackmeConf).map (serverView b!"/srv/hackme") =
      some [⟨[b!"hackme.click"], [(80, false), (443, true)], none,
              [⟨b!"=", b!"/", none, none, some b!"/srv/hackme/html", none⟩,
               ⟨b!"^~", b!"/vault/", some (some b!"vault"), some b!"htpasswd-vault",
                 some b!"/srv/hackme/html", none⟩,
               ⟨b!"^~", b!"/staff/", some (some b!"staff"), some b!"htpasswd-staff",
                 some b!"/srv/hackme/html", none⟩,
               ⟨b!"", b!"/files/", none, none, some b!"/srv/hackme/html", none⟩,
               ⟨b!"", b!"/docs/", none, none, some b!"/srv/hackme/html", some b!"/srv/hackme/docs/"⟩,
               ⟨b!"~", b!"\\.(png|svg|ico)$", none, none, some b!"/srv/hackme/html", none⟩,
               ⟨b!"=", b!"/health", none, none, some b!"/srv/hackme/html", none⟩,
               ⟨b!"", b!"/.well-known/acme-challenge/", none, none, some b!"/srv/hackme/html", none⟩]⟩,
            ⟨[b!"other.hackme.click"], [(80, false), (443, true)], some (404, none), []⟩] :=
  ⟨fun ds cfg w h => Spec.absolutize_text_faithful pfx ds cfg w h, Spec.resolveIn_spec,
    Spec.vector_hackme_config⟩

/-! ## RFC MUSTs, continued (R47) -/

/-- **R47. Dates are IMF-fixdates, other range units are ignored, proxied answers are not
evaluated.** Every date the server writes (`httpDate`, for every second from 1970 to the end of
9999) matches RFC 9110's IMF-fixdate grammar, written out from the RFC (`ImfFixdate`: day name,
comma, space, two-digit day, space, month name, space, four-digit year, space, `hh:mm:ss`, space,
`GMT`; no other whitespace). A `Range` field whose unit (what comes before its first `=`) is not
`bytes` in any mix of case is ignored: the whole file is answered. `condFinal`, the precondition step `answerRequest` applies, leaves a
proxied answer as it is (a gateway forwards the conditional fields and does not evaluate them).
Source: RFC 9110 §5.6.7, §13.2.1, §14.2. -/
theorem R47_rfc_musts :
    (∀ t : Int, 0 ≤ t → t < 253402300800 → ImfFixdate (httpDate t)) ∧
    (∀ size spec, (∀ u r, spec = u ++ 61 :: r → 61 ∉ u → lowerB u ≠ b!"bytes") →
      resolveRange size spec = .full) ∧
    (∀ h req up t m fb adds sets v,
      condFinal h req (.proxy up t m fb adds sets v) = .proxy up t m fb adds sets v) :=
  ⟨Spec.httpDate_imf, Spec.resolveRange_other_unit, Spec.condFinal_proxy⟩

/-! ## Closed functional gaps (R48–R54) -/

/-- **R48. The proxy speaks HTTP/1.1 upstream and never passes off a cut-short body as complete.**
The upstream request line carries HTTP/1.1, the proxy's own version (R40d). An upstream body whose
length is not known in advance (chunked or ending at the close) is re-chunked for an HTTP/1.1
client (`chunkOut`: not for HEAD, not for HTTP/1.0, which gets it delimited by the close); the
last chunk is sent only in the step in which the upstream body became complete, so a counted or
chunked upstream body cut short by the upstream's close leaves the client without a last chunk
(the connection is then closed): the answer is marked incomplete, as nginx does (RFC 9112 §8).
Data re-chunked this way is a chunked body the strict decoder of R34 reads back (vector). That
the shell sends exactly these bytes, one write per piece, and keeps the connection only after a
complete relay, is R45 (`relayRunE`, over the model).
Source: RFC 9112 §2.3, §6.3, §7.1, §8; nginx `proxy_http_version`, `chunked_transfer_encoding`. -/
theorem R48_proxy_http11 :
    (∀ m t host hs n, upstreamHead m t host hs n =
      m ++ [32] ++ t ++ b!" HTTP/1.1" ++ [13, 10] ++
        (upstreamFields host m hs n).flatMap renderField ++ [13, 10]) ∧
    (∀ minor head fr, chunkOut minor head fr = true ↔
      minor ≠ 0 ∧ head = false ∧ (fr = .chunked ∨ fr = .close)) ∧
    (∀ (st : RelaySt) (d : ByteArray),
      ((st.feedChunked d).1.complete = false →
        (st.feedChunked d).2 = chunkWire ((st.feed d).2.bytes d)) ∧
      ((st.eofChunked).2 ≠ [] → st.close.complete = true ∧ (st.eofChunked).2 = lastChunk)) ∧
    (RelaySt.counted 5).eofChunked = (.broken, []) ∧
    (RelaySt.chunks .start).eofChunked = (.broken, []) ∧
    chunkFeed 100 .start 0 (chunkWire b!"hello" ++ chunkWire [] ++ chunkWire b!", world" ++ lastChunk) =
      (.done 27, b!"hello, world") :=
  ⟨Spec.upstreamHead_request_line, Spec.chunkOut_spec, Spec.relay_lastChunk_complete,
    Spec.vector_relay_close.1, Spec.vector_relay_close.2.1, Spec.vector_rechunk⟩

/-- **R49. All three date formats are read, and entity-tag lists are split as the grammar says.**
`If-Modified-Since`, `If-Unmodified-Since` and `If-Range` dates are read in IMF-fixdate, RFC 850
and asctime form (the RFC's example gives the same instant in all three); an RFC 850 two-digit
year is 1970–2069, never more than 50 years ahead of a clock from 2019 on. In `If-Match` and
`If-None-Match` a comma inside a quoted tag belongs to the tag (`etagc` allows it), weak tags keep
`W/`, empty elements are dropped. An `If-Range` date is compared with the file's date (R37).
Source: RFC 9110 §5.6.7 (MUST accept all three formats), §8.8.3, §13.1.5. -/
theorem R49_dates_and_tags :
    parseHttpDate b!"Sun, 06 Nov 1994 08:49:37 GMT" = some 784111777 ∧
    parseHttpDate b!"Sunday, 06-Nov-94 08:49:37 GMT" = some 784111777 ∧
    parseHttpDate b!"Sun Nov  6 08:49:37 1994" = some 784111777 ∧
    (∀ yy, yy < 100 → 1970 ≤ rfc850Year yy ∧ rfc850Year yy ≤ 2069) ∧
    tagList b!"\"a,b\", W/\"c\"" = [b!"\"a,b\"", b!"W/\"c\""] :=
  ⟨Spec.vector_date_formats.1, Spec.vector_date_formats.2.1, Spec.vector_date_formats.2.2.1,
    Spec.rfc850Year_bounds, Spec.vector_tag_list.1⟩

/-- **R50. Byte ranges as RFC 9110 §14 and nginx read them, several as `multipart/byteranges`.**
The range unit is compared without regard to case and whitespace around elements is skipped; a
range set that is invalid (`9-0`, `abc`, a number of more than 18 digits) is refused with 416
(§14.2 allows ignoring or rejecting it; nginx rejects it); an empty set or another unit is
ignored. `bytes=first-last` is exactly: 416 if invalid or `first` is past the end, else `first`
to `last` cut at the end. The satisfiable ranges of a set are answered in the order asked: one as
a single part, several as a multipart answer, unless together they are longer than the file
(nginx's limit) or than `maxMultipart` (then the whole file, §14.2 MAY ignore); every part lies
in the file. A multipart answer's body is, for each part, CRLF, `--boundary`, CRLF, the part's
`Content-Type` and `Content-Range`, an empty line and its bytes, then the close delimiter; the
boundary (nginx's 20-digit counter) occurs in no part (RFC 2046 §5.1.1); the head has
`Content-Type: multipart/byteranges; boundary=…` and a `Content-Length` equal to the body's length
and no `Content-Range` (§15.3.7.2). A HEAD gets the head a GET gets (R40c).
That the shell builds the body from the file's bytes of each part (and falls back to the whole
file when a part is read short because the file changed) is R44 (`sendMultipart`, over the model).
Source: RFC 9110 §14.1–§14.2, §14.6, §15.3.7.2; RFC 2046 §5.1.1; nginx `ngx_http_range_filter`. -/
theorem R50_ranges_multipart :
    (∀ size a b s e, parseNat? a = some s → parseNat? b = some e →
      resolveRange size (b!"bytes=" ++ a ++ 45 :: b) =
        if e < s ∨ size ≤ s then .unsat else .part s (min e (size - 1))) ∧
    (∀ size spec, (∀ a b, resolveRange size spec = .part a b → a ≤ b ∧ b < size) ∧
      (∀ qs, resolveRange size spec = .multi qs →
        (∀ p ∈ qs, p.1 ≤ p.2 ∧ p.2 < size) ∧ 2 ≤ qs.length ∧ partsLen qs ≤ size ∧
          partsLen qs ≤ maxMultipart)) ∧
    (∀ seed mime size ps datas k fs body,
      multipartAnswer seed mime size ps datas = some (k, fs, body) →
      datas.map List.length = ps.map (fun p => p.2 + 1 - p.1) ∧
      body = ((ps.zip datas).map fun x =>
          crlf ++ b!"--" ++ boundaryOf k ++ crlf ++ encapsulated mime size x.1 x.2).flatten ++
        crlf ++ b!"--" ++ boundaryOf k ++ b!"--" ++ crlf ∧
      (∀ x ∈ ps.zip datas, ¬ ∃ u w,
        encapsulated mime size x.1 x.2 = u ++ b!"--" ++ boundaryOf k ++ w) ∧
      fs = [(b!"Content-Type", b!"multipart/byteranges; boundary=" ++ boundaryOf k),
            (b!"Content-Length", decDigits body.length)]) ∧
    resolveRange 1000 b!"Bytes=0-1" = .part 0 1 ∧
    resolveRange 1000 b!"bytes= 0-1" = .part 0 1 ∧
    resolveRange 1000 b!"bytes=9-0" = .unsat ∧
    resolveRange 1000 b!"bytes=0-1, 5-6" = .multi [(0, 1), (5, 6)] ∧
    resolveRange 1000 b!"bytes=0-999,0-999" = .full :=
  ⟨Spec.resolveRange_first_last_spec, Spec.resolveRange_parts_spec, Spec.multipartAnswer_spec,
    Spec.vector_range_nginx.1, Spec.vector_range_nginx.2.1, Spec.vector_range_nginx.2.2.1,
    Spec.vector_range_nginx.2.2.2.2.2.2.1, Spec.vector_range_nginx.2.2.2.2.2.2.2.1⟩

/-- **R51. Where nginx's answer is as correct, leannginx answers the same.** A fragment in the
request target is dropped (`GET /a.txt#frag` asks for `/a.txt`; the request's target is the bytes
before the first `#`). Status lines and pages use nginx's words: 302 is "Moved Temporarily" on
the status line and "302 Found" on its page, 401's page says "401 Authorization Required"; a
status nginx has no page for (418, …) is answered with an empty body and no `Content-Type`; 412
and 416 answers carry nginx's page. (Also, not in the statement: a `return` text is typed by the
URI's extension; an `error_page` file carries its `ETag`, `filePlan_error`.)
Source: RFC 3986 §3.5; RFC 9110 §15; nginx `ngx_http_special_response.c`. -/
theorem R51_nginx_compat :
    (parseRequest b!"GET /a.txt#frag HTTP/1.1\r\nHost: x").toOption.map (·.path) = some b!"/a.txt" ∧
    (∀ t, ∃ f, t = dropFragment t ++ f ∧ (35 : UInt8) ∉ dropFragment t ∧
      (f = [] ∨ f.head? = some 35)) ∧
    statusLine 302 = b!"HTTP/1.1 302 Moved Temporarily\r\n" ∧
    pageReason 302 = b!"Found" ∧ pageReason 401 = b!"Authorization Required" ∧
    errorBody 418 true = ([], []) ∧ hasPage 412 = true ∧ hasPage 416 = true ∧
    (∀ code tokens, hasPage code = false → errorBody code tokens = ([], [])) :=
  ⟨Spec.vector_fragment.1, Spec.dropFragment_spec, Spec.vector_nginx_pages.1,
    Spec.vector_nginx_pages.2.1, Spec.vector_nginx_pages.2.2.1, Spec.vector_nginx_pages.2.2.2.1,
    Spec.vector_nginx_pages.2.2.2.2.1, Spec.vector_nginx_pages.2.2.2.2.2.1,
    fun code tokens h => (Spec.errorBody_nopage code tokens h).1⟩

/-- **R52. What a common nginx configuration needs but leannginx does not implement is refused by
`nginx -t`.** A named location (`location @name`) is refused with an explanation, never accepted
and ignored (R28's closed world: a location form not implemented is an error). The statement
covers named locations; that nested locations, regex server names and `error_page … =code` are
refused in every configuration is R59; `limit_req`/`limit_conn` are implemented (R55–R57). Multipart ranges,
the HTTP/1.1 upstream and the compatibility items above are implemented (R48–R51).
Source: nginx `location`, `server_name`. -/
theorem R52_refused_forms :
    locHead [b!"@name"] = .error "named locations (@name) are not supported" :=
  rfl

/-- **R53. `proxy_pass` with a URI part cannot be walked out of it.** For every configuration and
request that routing forwards to an upstream with a URI part `u` (`proxy_pass http://h/u…`), the
upstream target is `p` (then the query), where `p` starts with `u` as configured (percent-encoded)
and has no segment that some servers read as `.` or `..` (`.`, `..`, `..;x`, a backslash), neither
as sent nor once percent-decoded. With `location /public { proxy_pass http://up/public/; }`,
`GET /public../admin/secret` is refused (400) instead of reaching `/admin/secret`; nginx 1.30.9
forwards `/public/../admin/secret`.
Source: nginx `proxy_pass`; CWE-22, CWE-436. -/
theorem R53_proxy_uri_confined (h : HttpConf) (sv : Server) (req : Request) (v : Vars) (np : NPath)
    (o : Bytes → Option Kind) (up : Upstream) (target u : Bytes)
    (hr : (route h sv req v np).run o = .proxy up target) (hu : up.uri = some u) :
    ∃ p rest, target = withQuery p req.query ∧ p = percentEncode u ++ rest ∧
      (∀ s ∈ splitOnByte 47 p, proxyAmbiguous s = false) ∧
      ∃ d, percentDecode p = some d ∧ ∀ s ∈ splitOnByte 47 d, proxyAmbiguous s = false :=
  Spec.route_proxy_uri_confined h sv req v np o up target u hr hu

/-- **R54. `nginx -t` warns about every directive it accepts without effect.** If `nginx -t`
accepts a configuration, every directive of `ignoredDirectives` in it (main level, `http`, every
`server`, every `location`) gets its warning (`ignoredWarning`). The limits leannginx does not
take from the configuration (`keepalive_requests`, `client_header_timeout`, the body, send and
proxy timeouts) and the TLS knobs (`ssl_protocols`, `ssl_ciphers`, …) are among them; the only
directives accepted silently are process-model and buffer knobs (`silentDirectives`, listed).
Source: CWE-1188; nginx `nginx -t`. -/
theorem R54_no_silent_knobs :
    (∀ ds cfg w, elabConfig ds = .ok (cfg, w) →
      (∀ d ∈ ds, d.name ∈ ignoredDirectives → ignoredWarning d.name ∈ w) ∧
      (∀ hd ∈ ds, hd.name = b!"http" → ∀ hb, hd.block = some hb →
        (∀ c ∈ hb, c.name ∈ ignoredDirectives → ignoredWarning c.name ∈ w) ∧
        ∀ sd ∈ hb, sd.name = b!"server" → ∀ sb, sd.block = some sb →
          (∀ c ∈ sb, c.name ∈ ignoredDirectives → ignoredWarning c.name ∈ w) ∧
          ∀ ld ∈ sb, ld.name = b!"location" → ∀ lb, ld.block = some lb →
            ∀ c ∈ lb, c.name ∈ ignoredDirectives → ignoredWarning c.name ∈ w)) ∧
    silentDirectives = [b!"pid", b!"sendfile", b!"tcp_nopush", b!"tcp_nodelay",
      b!"types_hash_max_size", b!"types_hash_bucket_size", b!"server_names_hash_bucket_size",
      b!"server_names_hash_max_size", b!"worker_rlimit_nofile", b!"client_body_buffer_size",
      b!"reset_timedout_connection", b!"open_file_cache", b!"ssl_buffer_size"] ∧
    (∀ n ∈ [b!"keepalive_requests", b!"client_header_timeout", b!"client_body_timeout",
        b!"send_timeout", b!"proxy_read_timeout", b!"proxy_connect_timeout", b!"proxy_send_timeout",
        b!"ssl_protocols", b!"ssl_ciphers", b!"ssl_prefer_server_ciphers", b!"ssl_session_tickets",
        b!"http2"], n ∈ ignoredDirectives) :=
  ⟨Spec.elabConfig_warns_ignored, Spec.vector_directive_classes.1, Spec.vector_directive_classes.2⟩

/-- **R55. `limit_req` lets a client through at the configured rate, plus the burst.** nginx:
"the leaky bucket method … requests are processed at a defined rate … excessive requests are
delayed until their number exceeds the maximum burst size in which case the request is terminated
with an error" (503 by default, `limit_req_status`). Over every sequence of the shell's limiter
calls from a fresh limiter, in clock order, the requests of one client address that a zone with
rate `r` (milli-requests per second) lets through during any window `[t0, t1]` (ms) satisfy
`10^6 · count ≤ r · (t1 − t0) + 10^6 · (B + 1)`, `B` the largest `burst` of the lines naming the
zone, whatever the other clients do (`+ 1`: nginx lets through the request that finds the bucket
empty). The bound is reached: with `burst=0` a client's first request passes and a second one in
the same millisecond is refused. A request let through waits nginx's delay: none with `nodelay`,
`(e − d·1000)·1000 / r` ms above `delay=d`.
Source: nginx `ngx_http_limit_req_module` (`limit_req`, `limit_req_zone`, `limit_req_status`);
CWE-770, CWE-307. -/
theorem R55_limit_req :
    (∀ (seed : Nat) (rz : List ReqZone) (cz : List ConnZone) (j : Nat) (z : ReqZone), rz[j]? = some z →
      ∀ (evs : List LimEvent) (k : ClientAddr) (t0 t1 B : Nat),
        List.Pairwise (fun a b => a.time ≤ b.time) evs →
        (∀ now a rg cg r, LimEvent.ask k now a rg cg ∈ evs → reqAskOf a.reqs z = some r → r.burst ≤ B) →
        1000000 * reqPassed rz cz z k t0 t1 (Limiter.init seed rz cz) evs ≤
          z.rate * (t1 - t0) + 1000000 * (B + 1)) ∧
    (∀ (rate seed : Nat) (t : Table ReqNode) (k : ClientAddr) (now : Nat), 0 < t.size →
      t.eff seed k = none →
      ∃ t1, reqTry rate seed t k now 0 = some (0, t1) ∧ reqTry rate seed t1 k now 0 = none) ∧
    (∀ (rate seed : Nat) (t : Table ReqNode) (k : ClientAddr) (now burst e : Nat) (t' : Table ReqNode),
      0 < t.size → reqTry rate seed t k now burst = some (e, t') → ∀ n, t.lookup seed k = some n →
        e = (n.excess + 1000) - rate * (now - n.last) / 1000 ∧ e ≤ burst * 1000 ∧
        t'.lookup seed k = some ⟨e, if now - n.last = 0 then n.last else now⟩) ∧
    (∀ rate e d : Nat, limitDelayMs rate e none = 0 ∧
      (e ≤ d * 1000 → limitDelayMs rate e (some d) = 0) ∧
      (d * 1000 < e → limitDelayMs rate e (some d) = (e - d * 1000) * 1000 / max 1 rate)) :=
  ⟨Spec.limit_req_window, Spec.limit_req_first_then_refused,
    fun rate seed t k now burst e t' hs h n hn => Spec.reqTry_spec rate seed t k now burst e t' hs h n hn,
    Spec.limitDelayMs_spec⟩

/-- **R56. `limit_conn` caps the requests in progress per client.** nginx: "limit the number of
connections per the defined key … only connections with a request being processed are counted"
(503 by default, `limit_conn_status`). Over every sequence of the shell's limiter calls from a
fresh limiter, the count a zone keeps for a client address is exactly the number of its requests
that took a place and have not finished, and it never exceeds the largest `limit_conn` number of
the lines naming the zone; a request that finds the count at the limit is refused.
Source: nginx `ngx_http_limit_conn_module` (`limit_conn`, `limit_conn_zone`, `limit_conn_status`);
CWE-770. -/
theorem R56_limit_conn :
    (∀ (seed : Nat) (rz : List ReqZone) (cz : List ConnZone) (j : Nat) (z : ConnZone), cz[j]? = some z →
      ∀ (k : ClientAddr) (M : Nat) (evs : List LimEvent),
        (∀ now a rg cg c, LimEvent.ask k now a rg cg ∈ evs → connAskOf a.conns z = some c → c.max ≤ M) →
        ∃ t, (limAfter rz cz (Limiter.init seed rz cz) evs).conns[j]? = some t ∧
          connCount seed t k = connHeld rz cz z k (Limiter.init seed rz cz) evs 0 ∧
          connHeld rz cz z k (Limiter.init seed rz cz) evs 0 ≤ M) ∧
    (∀ (seed : Nat) (t : Table Nat) (k : ClientAddr) (m : Nat), m ≤ connCount seed t k →
      connAcquire seed t k m = none) :=
  ⟨Spec.limit_conn_bound, Spec.connAcquire_at_limit⟩

/-- **R57. Limits come before access control and authentication, each is decided once, and a
zone's memory is bounded.** nginx runs `limit_req` and `limit_conn` in the pre-access phase,
before `allow`/`deny` and `auth_basic` (access phase), once per request. A hop whose limits are
undecided stops before any `stat`, access rule or password check to ask the limiter; a refusal
is answered by the hop that asked, whatever the credentials, user files and access rules; the
limiter's answer leaves the hop nothing more to ask, so the shell asks at most twice per request
(once for `limit_req`, once for `limit_conn`). After any sequence of calls every zone has exactly
its configured number of lists (`size/64/8` for `limit_req_zone`, `size/32/8` for
`limit_conn_zone`) of at most 8 states each (and one debt state per list), so no client can make
the server keep more state than the configuration sized.
Source: nginx phases (`NGX_HTTP_PREACCESS_PHASE` before `NGX_HTTP_ACCESS_PHASE`),
`limit_req_zone`/`limit_conn_zone` `size`; CWE-770, CWE-400. -/
theorem R57_limit_order_memory :
    (∀ (seed : Nat) (rz : List ReqZone) (cz : List ConnZone) (evs : List LimEvent),
      ZonesOk rz cz (limAfter rz cz (Limiter.init seed rz cz) evs)) ∧
    (∀ (c : ServeCtx) (fuel : Nat) (np : NPath) (q : Option Bytes) (m : Bytes)
      (e : Option (Nat × List (Bytes × Bytes))), c.gate np (fuel + 1) = .ask →
      serveLoop c (fuel + 1) np q m e = .done (.limit (c.limits np) (fuel + 1))) ∧
    (∀ (c : ServeCtx) (np : NPath) (q : Option Bytes) (m : Bytes) (n code : Nat),
      c.gate np n = .refuse code → c.hopAt np q m n = .done (.error code)) ∧
    (∀ (rz : List ReqZone) (cz : List ConnZone) (lim : Limiter) (k : ClientAddr) (now : Nat)
      (a : LimitAsk) (g : Gates) (n : Nat), limitAsks a g.req g.conn = true →
      gateAt (g.after n (limitDecide rz cz lim k now a g.req g.conn).2.1
        (limitDecide rz cz lim k now a g.req g.conn).2.2.1) a n ≠ .ask) :=
  ⟨Spec.limit_zone_memory, Spec.serveLoop_limit_ask, Spec.hopAt_refused,
    fun rz cz lim k now a g n h => Spec.limitDecide_progress rz cz lim k now a g n h⟩

/-- **R58. An absolute `index` file is an internal redirect, like any other.** nginx: "The last
element of the list can be a file with an absolute path" and "using an index file causes an
internal redirect". For a directory request, the first `index` name that is a safe segment and
exists is served by an internal redirect to it; an absolute name reached in the list is an
internal redirect to that path with the request's query, without a `stat`; then a listing, 403
or 404. As in nginx (`ngx_http_index_test_dir`), a relative name that is missing makes the
directory itself be checked: when it is not a directory the answer is 404, also when a later
absolute name would have redirected. Routing starts again at the target, so every guarantee of internal redirects holds for it
(R14, R29: the target location's `allow`/`deny` and `auth_basic`, confinement under its root).
`nginx -t` accepts an absolute name only as the last of its directive and only when it normalises.
Source: nginx `ngx_http_index_module`; RFC 3986 §5.2.4. -/
theorem R58_absolute_index :
    (∀ (eff : Settings) (np : NPath) (base : Bytes) (segs idxs : List Bytes) (o : Bytes → Option Kind),
      (serveDir eff np base segs idxs).run o =
        if ((idxs.takeWhile (fun i => !(segOk i && statFile (o (base ++ joinSegs (segs ++ [i]))) ||
            i.head? == some 47))).any segOk && !statDir (o (base ++ joinSegs segs))) = true then .error 404
        else
        match idxs.find? (fun i => segOk i && statFile (o (base ++ joinSegs (segs ++ [i]))) ||
            i.head? == some 47) with
        | some i =>
          if i.head? == some 47 then
            (match normalizeDecoded i with
             | some np' => .internal np' none
             | none => .error 500)
          else .internal ⟨np.segs ++ [i], false⟩ none
        | none =>
          match o (base ++ joinSegs segs) with
          | some .dir => if eff.autoindex.getD false then .autoindex (base ++ joinSegs segs) else .error 403
          | _ => .error 404) ∧
    (∀ d : Directive, argsError d = none → literalDirectives.contains d.name = true →
      argRefs d.args = [] ∧ (d.name = b!"index" → (∀ a ∈ d.args.dropLast, a.head? ≠ some 47) ∧
        ∀ a ∈ d.args, a.head? = some 47 → (normalizeDecoded a).isSome = true)) :=
  ⟨fun eff np base segs idxs o => Spec.serveDir_rule eff np base segs idxs o,
    fun d h hd => Spec.argsError_literal d h hd⟩

/-- **R59. Nested locations, regex server names and `error_page … =code` are refused in every
configuration.** leannginx implements none of them, so `nginx -t` refuses them wherever they
stand instead of accepting a configuration that would behave differently: for every
configuration it accepts, no directive of `http`, of a `server` or of a `location` is a regex
`server_name` (`~…`) or an `error_page` with `=code`, and no directive of a location is a
`location`.
Source: nginx `location`, `server_name`, `error_page`; CWE-1188. -/
theorem R59_unsupported_refused :
    ∀ ds cfg w, elabConfig ds = .ok (cfg, w) →
      ∃ hd hb, httpDirs ds = [hd] ∧ hd.block = some hb ∧ (∀ c ∈ hb, ¬ Unsupported c) ∧
        ∀ sd ∈ serverDirs hb, ∃ sb, sd.block = some sb ∧ (∀ c ∈ sb, ¬ Unsupported c) ∧
          ∀ ld ∈ locDirs sb, ∃ lb, ld.block = some lb ∧
            ∀ c ∈ lb, ¬ Unsupported c ∧ c.name ≠ b!"location" :=
  Spec.elabConfig_refuses_unsupported

/-- **R60. The work of a password check does not depend on the user name or the password.** For
every user file, the check of a request's Basic credentials costs the same for every user name
(known, unknown, or with an unusable hash) and every password of at most 64 bytes: a fixed number
of SHA-256 compressions (`workBound 64 R + 1`, `R` the file's largest `rounds`), one visit of each
entry of the file and 43 compared encoding bytes; between 65 and 511 bytes it depends on the
password's length only. The comparison of the encodings runs 43 steps without an early exit and
is equality, and the check the binary runs decides as `checkRun`. The cost model counts the
operations named; the time each takes on the machine (the compiled SHA-256, the allocator) is
trusted.
Source: CWE-208 (observable timing discrepancy), CWE-203; RFC 7617 §4. -/
theorem R60_auth_cost :
    (∀ (users : List (Bytes × Bytes)) (u u' pw pw' : Bytes),
      pw.length ≤ uniformPasswordLen → pw'.length ≤ uniformPasswordLen →
      (checkRun users u pw).2 = (checkRun users u' pw').2 ∧
        (checkRun users u pw).2 = ⟨workBound uniformPasswordLen (fileRounds users) + 1, users.length, 43⟩) ∧
    (∀ (users : List (Bytes × Bytes)) (u u' pw pw' : Bytes), pw.length = pw'.length →
      pw.length ≤ maxPasswordLen → (checkRun users u pw).2 = (checkRun users u' pw').2) ∧
    (∀ (users : List (Bytes × Bytes)) (authz authz' : Option Bytes) (u u' pw pw' : Bytes),
      authz.bind basicCreds = some (u, pw) → authz'.bind basicCreds = some (u', pw') →
      pw.length ≤ uniformPasswordLen → pw'.length ≤ uniformPasswordLen →
      basicOkCost users authz = basicOkCost users authz') ∧
    (∀ a b : List UInt8, a.length = 43 → (ctEq a b = true ↔ a = b)) ∧
    (∀ (users : List (Bytes × Bytes)) (u p : Bytes) (authz : Option Bytes),
      authz.bind basicCreds = some (u, p) → p.length ≤ maxPasswordLen →
      basicOk users authz = (checkRun users u p).1) :=
  ⟨Spec.authCost_uniform, Spec.authCost_length_only, Spec.basicOkCost_uniform, Spec.ctEq_is_eq,
    Spec.basicOk_runs_checkRun⟩

/-! ## RFC rows of the second round -/

/-- **R61. Fields the server does not act on are ignored.** For every field name `x` other than
`Authorization` and the four preconditions an in-memory answer evaluates, a request without its
`x` fields gets exactly the same answer (`answerRequest`, for the same variables); for every `x`
other than the preconditions, `If-Range`, `Range` and `Accept-Encoding`, a file's plan (status,
fields and bytes, `filePlan`) is the same too; keep-alive reads only `Connection` and
`100 Continue` only `Expect`. In particular `Upgrade` (in HTTP/1.0 or 1.1: the server never
switches protocols, and the proxy never forwards it), `Content-Range` in a request, and `If-Range`
for an answer that does not support ranges (in-memory answers, listings, errors) change nothing.
Not covered: a configuration can read any field itself (`$http_x` in `return`, `add_header`,
`proxy_set_header`); then that field matters because the operator asked for it.
Source: RFC 9110 §7.8, §13.1.5, §14.4. -/
theorem R61_ignored_fields :
    (∀ x : Bytes, x ∉ [b!"authorization", b!"if-match", b!"if-none-match", b!"if-modified-since",
        b!"if-unmodified-since"] →
      ∀ (h : HttpConf) (port : Nat) (tls : Bool) (sni : Option Bytes) (req : Request)
        (vars : Server → Vars) (users : Bytes → List (Bytes × Bytes)),
        answerRequest h port tls sni { req with headers := req.headers.filter (fun f => f.1 != x) }
          vars users = answerRequest h port tls sni req vars users) ∧
    (∀ x : Bytes, x ∉ [b!"if-match", b!"if-none-match", b!"if-modified-since", b!"if-unmodified-since",
        b!"if-range", b!"range", b!"accept-encoding"] →
      ∀ (types : List (Bytes × Bytes)) (req : Request) (path : Bytes) (size : Nat) (mtime now : Int)
        (eff : Settings) (err : Option (Nat × List (Bytes × Bytes))),
        filePlan types { req with headers := req.headers.filter (fun f => f.1 != x) } path size mtime
          now eff err = filePlan types req path size mtime now eff err) ∧
    (∀ (x : Bytes) (req : Request), b!"connection" ≠ x →
      ({ req with headers := req.headers.filter (fun f => f.1 != x) } : Request).keepAlive = req.keepAlive) ∧
    (∀ (x : Bytes) (req : Request), b!"expect" ≠ x →
      ({ req with headers := req.headers.filter (fun f => f.1 != x) } : Request).wants100Continue =
        req.wants100Continue) ∧
    (b!"upgrade" ∉ [b!"authorization", b!"if-match", b!"if-none-match", b!"if-modified-since",
        b!"if-unmodified-since"] ∧
      b!"upgrade" ∉ [b!"if-match", b!"if-none-match", b!"if-modified-since", b!"if-unmodified-since",
        b!"if-range", b!"range", b!"accept-encoding"] ∧
      b!"content-range" ∉ [b!"authorization", b!"if-match", b!"if-none-match", b!"if-modified-since",
        b!"if-unmodified-since"] ∧
      b!"content-range" ∉ [b!"if-match", b!"if-none-match", b!"if-modified-since",
        b!"if-unmodified-since", b!"if-range", b!"range", b!"accept-encoding"] ∧
      b!"if-range" ∉ [b!"authorization", b!"if-match", b!"if-none-match", b!"if-modified-since",
        b!"if-unmodified-since"]) ∧
    hopByHop.contains b!"upgrade" = true :=
  ⟨fun x hx h port tls sni req vars users => Spec.answerRequest_dropField x hx h port tls sni req vars users,
    fun x hx types req path size mtime now eff err =>
      Spec.filePlan_dropField x hx types req path size mtime now eff err,
    fun x req hx => (Spec.keep_continue_dropField x req).1 hx,
    fun x req hx => (Spec.keep_continue_dropField x req).2 hx,
    Spec.ignored_fields, by decide⟩

/-- **R62. The proxy forwards conditional fields, and frames an upstream status by its class.**
Every `If-Match`, `If-None-Match`, `If-Modified-Since`, `If-Unmodified-Since` and `If-Range` field
of a proxied request is forwarded (unless the client named it in `Connection`, which makes it
hop-by-hop); the proxy itself evaluates none of them (R37: proxied answers are left alone). For
a final upstream status other than 204 and 304, the end of the body is found exactly as for the
`x00` status of its class (an unknown 1xx other than 101 is interim like 100, R35); the status
itself is relayed unchanged.
Source: RFC 9110 §7.6.1, §13.2.1, §15. -/
theorem R62_proxy_conditionals_and_classes :
    (∀ (hs : List (Bytes × Bytes)) (f : Bytes × Bytes), f ∈ hs →
      wireName f.1 ∈ [b!"if-match", b!"if-none-match", b!"if-modified-since", b!"if-unmodified-since",
        b!"if-range"] →
      wireName f.1 ∉ connTokens hs → f ∈ forwardable hs) ∧
    (∀ (code : Nat) (hs : List (Bytes × Bytes)), 200 ≤ code → code < 600 → code ≠ 204 → code ≠ 304 →
      upstreamFraming code hs = upstreamFraming (code / 100 * 100) hs) :=
  ⟨fun hs f hf hc hn => Spec.forwardable_conditional hs f hf hc hn,
    fun code hs h2 h6 h4 h3 => Spec.upstreamFraming_class code hs h2 h6 h4 h3⟩

/-- **R63. `100 Continue` is sent without waiting for the content.** In every exchange of a
connection (R43), the reads before the `100 Continue` were all made while the request head was
still incomplete (before each of them `connStep` said `readHead`): once the head is complete the
server reads nothing before it sends the `100 Continue` (for a request that asked, HTTP/1.1 with
`Expect: 100-continue`) or answers; only then are the content's bytes read. The same holds when a
connection ends while the content is read. The proxy does the same as an origin server: it answers
the expectation itself and does not forward `Expect` (R31).
Source: RFC 9110 §10.1.1. -/
theorem R63_continue_first :
    ∀ (cx : Shell.Ctx) (ch : Chan) (sc : Bytes) (sni : Option Bytes) (pend pend' : Bytes)
      (keep : Bool) (E : List Ev), Exchange cx ch sc sni pend pend' keep E →
      ∃ R1 C R2 A, E = R1 ++ C ++ R2 ++ A ∧
        (∀ e ∈ R1, ∃ d, e = .recv ch (.data d)) ∧ (∀ e ∈ R2, ∃ d, e = .recv ch (.data d)) ∧
        (C = [] ∨ C = [continueEv ch]) ∧
        ∀ j, j < R1.length → ∀ b : ByteArray, b.data.toList = pend ++ rxData ch (R1.take j) →
          ∃ k, connStep b 0 (bodyLimit cx.http) = .readHead k :=
  fun _ _ _ _ _ _ _ _ h => by
    obtain ⟨R1, C, R2, A, _, _, _, _, hE, hR1, hH, hR2, hC, -⟩ := h
    exact ⟨R1, C, R2, A, hE, hR1, hR2, hC.imp_right (·.2), hH⟩

/-- **R64. On an `ssl` port, HTTP goes to the TLS link as application data, and the connection
ends with `close_notify`.** For every connection on an `ssl` port (a `ConnTrace` on the TLS channel,
R43), the records it asks its TLS link for are application data records (content type 23, never
empty) that carry, in order, exactly the HTTP bytes the connection sends, followed by exactly one
`close_notify` alert, the last record; nothing goes to the plain socket (R43). The record
`LeanTLS.Server.Conn.close` sends opens to that alert (LeanTLS's record round-trip). What LeanTLS
puts on the wire for these requests is R73.
Source: RFC 9112 §9.7, §9.8; RFC 9846 §5.1, §6.1. -/
theorem R64_tls_records :
    (∀ (cx : Shell.Ctx) (sc : Bytes) (sni : Option Bytes) (p : Bytes) (es : List Ev),
      ConnTrace cx .tls sc sni p es →
      ∃ pre, tlsPlan es = pre ++ [(21, closeNotify)] ∧ (∀ r ∈ pre, r.1 = 23 ∧ r.2 ≠ []) ∧
        pre.flatMap (·.2) = txData .tls es) ∧
    (∀ (key iv : ByteArray) (seq : Nat),
      let r := LeanTLS.Record.sealRecord key iv seq 21 ⟨closeNotify.toArray⟩
      LeanTLS.Record.openRecord key iv seq (r.extract 0 5) (r.extract 5 r.size) =
        some (⟨closeNotify.toArray⟩, 21)) :=
  ⟨fun cx sc sni p es h => Spec.tls_records cx sc sni p es h, Spec.tlsContract_close⟩

/-! ## The limiter's I/O -/

/-- **R67. A `limit_req` delay is waited exactly, and `limit_conn` places are given back on every
exit path.** The shell's request code (`Shell.handle`, which `lnginx` runs for every request; it
runs `answerRequest`, asks the worker's limiter when a hop's limits are undecided, waits, runs
again and answers) over the model, in every world (any limiter state shared with other
connections, any clock, files, network; failed writes, upstream failures and exceptions
included): the limiter calls and waits it makes are a `LimLog` of the connection's client: every
wait directly follows the question that decided it and lasts exactly the delay that question's
reply gave (nginx: "excessive requests are delayed"), and every question whose reply took
`limit_conn` places is matched by exactly one `free` of exactly those places, after everything the
request did after the question (the answer, the file, the proxy's relay), whether that returned or
threw (nginx: "only connections with a request being processed are counted"); the answer itself
never touches the limiter. The limiter's clock never goes back (`limTrans` uses `max now last`),
so the calls of all connections, in the order the mutex takes them, are `LimEvent`s in time
order whose limiter is `limAfter` of them; hence R55's window bound holds for the shell's calls
with no assumption on the connections' clocks or interleaving.
Trusted: that `Main.ioOps.limit` applies `limTrans` to the shared state under one mutex and that
`Main.ioOps.sleep` waits the given milliseconds (`Std.Async.sleep`).
Source: nginx `ngx_http_limit_req_module`, `ngx_http_limit_conn_module`; CWE-770. primary-spec -/
theorem R67_limiter_io (S : Snap) (cx : Shell.Ctx) (ch : Chan) (sc : Bytes) (sni : Option Bytes) :
    (∀ (req : Request) (body : ByteArray) (w : World), ∃ L,
      (run (Shell.handle (mops S) cx (mLink ch sc sni) req body) w).2.lio = w.lio ++ L ∧
      LimLog cx.client L) ∧
    (∀ (rz : List ReqZone) (cz : List ConnZone) (c : LimCall) (s : LimState),
      s.2 ≤ (limTrans rz cz c s).2.2) ∧
    (∀ (rz : List ReqZone) (cz : List ConnZone) (cs : List LimCall) (s : LimState),
      List.Pairwise (fun a b => a.time ≤ b.time) (limTransRun rz cz s cs).2 ∧
      (limTransRun rz cz s cs).1.1 = limAfter rz cz s.1 (limTransRun rz cz s cs).2) ∧
    (∀ (seed : Nat) (rz : List ReqZone) (cz : List ConnZone) (j : Nat) (z : ReqZone),
      rz[j]? = some z → ∀ (cs : List LimCall) (k : ClientAddr) (t0 t1 B : Nat),
      (∀ now a rg cg r, LimEvent.ask k now a rg cg ∈ (limTransRun rz cz (Limiter.init seed rz cz, 0) cs).2 →
        reqAskOf a.reqs z = some r → r.burst ≤ B) →
      1000000 * reqPassed rz cz z k t0 t1 (Limiter.init seed rz cz)
          (limTransRun rz cz (Limiter.init seed rz cz, 0) cs).2 ≤
        z.rate * (t1 - t0) + 1000000 * (B + 1)) :=
  ⟨fun req body w => Spec.handle_limLog S cx ch sc sni req body w,
    fun rz cz c s => (Spec.limTrans_times rz cz c s).1,
    fun rz cz cs s => Spec.limTransRun_events rz cz cs s,
    fun seed rz cz j z hz cs k t0 t1 B hB => Spec.limTrans_window seed rz cz j z hz cs k t0 t1 B hB⟩

/-! ## Regex captures -/

/-- **R68. `$1` … `$9` are PCRE's captures, computed without backtracking.** In a regex location
(`location ~ p` / `~* p`), `return`, `try_files` and `proxy_pass` may use the captures `$1` …
`$9` of the location's pattern on the routed path, as in nginx. They are computed by a thread
machine (`capMatch`) that reads the path once, byte by byte, and never backtracks:
* it finds a match exactly when the location's regex matches (R6's `regexMatches`), whenever its
  capture program compiles, which `nginx -t` guarantees for every accepted location that uses
  captures;
* its captures are PCRE's: those of the first match in PCRE's search order (`pcreFirst`, written
  from PCRE's documentation: leftmost start, then backtracking order), so alternation prefers the
  left alternative, greedy quantifiers the longest and lazy ones the shortest extent that lets the
  rest match, a repeated group keeps its last iteration, and a group that took no part is empty;
* it holds at most `(leafConts P.prog []).length + 1` threads after any prefix of the input: the
  work per byte is bounded by a constant of the pattern, as for R6;
* a capture is a contiguous piece of the routed path, and `$n` reads it from the hop's variables,
  so the guarantees that hold for every value of the variables apply to captures: confinement of
  `try_files` (R7), the upstream target (R17, R53: a capture template `proxy_pass http://h/u$1`
  gives `percentEncode u` followed by the percent-encoded expansion, checked like the routed
  path), and redirect targets (R33); a capture cannot add CR or LF to a head.
Source: PCRE2 `pcre2pattern` (backtracking order, "Repeated subpatterns"), `pcre2api`
(unset groups); nginx `ngx_http_regex_exec`, `location`, `return`, `try_files`, `proxy_pass`;
CWE-1333 (no exponential backtracking). primary-spec -/
theorem R68_regex_captures :
    (∀ ci p re P, compileRegex ci p = .ok re → compileCap ci p = .ok P →
      ∀ w, (capMatch P w).isSome = regexMatches re w) ∧
    (∀ d l, elabLocation d = .ok l → locUsesCaps l = true → ∀ re, l.kind = .regex re →
      ∃ P, capProgOf l = some P ∧ ∀ w, (capMatch P w).isSome = regexMatches re w) ∧
    (∀ P w, capMatch P w = pcreFirst P w) ∧
    (∀ P u, (capState P u).length ≤ (leafConts P.prog []).length + 1 ∧
      ∀ v, capMatch P (u ++ v) = vmRun (capState P u) u.length v) ∧
    (∀ l uri, locCaps l uri = (if locUsesCaps l then
        match capProgOf l with
        | some P => match pcreFirst P uri with
          | some c => capTexts uri c
          | none => []
        | none => []
      else []) ∧ ∀ x ∈ locCaps l uri, x <:+: uri) ∧
    (∀ (v : Vars) d, isCapName [d] = true → v.lookup [d] = some (v.caps.getD (d.toNat - 48) [])) :=
  ⟨fun ci p re P hr hP w => capMatch_isSome_iff ci p re P hr hP w,
    fun d l h hu re hk => Spec.elabLocation_capProg d l h hu re hk,
    Spec.capMatch_pcre,
    fun P u => ⟨capState_length P u, fun v => capMatch_trace P u v⟩,
    fun l uri => ⟨Spec.locCaps_pcre l uri, Spec.locCaps_infix l uri⟩,
    Spec.lookup_cap⟩

/-! ## `limit_req` zones evict -/

/-- **R69. A full `limit_req` zone evicts the least recently used state instead of refusing new
clients, without resetting anyone's bucket.** nginx: "If the zone storage is exhausted, the least
recently used state is removed" (`limit_req_zone`); for `limit_conn` "the server will return the
error" when the zone is full (R56 keeps that). A request is refused by a zone exactly when its
level is above `burst · 1000`, never for lack of room. When its key has no state and the key's list
(at most 8 states) has neither a free place nor a stale state, the list's last pair, the least
recently written one (every request let through puts its key first), is evicted, and what is left
of its bucket is kept as the list's debt (the larger of it and the old debt, written at `now`).
For every other key, the state it starts from is kept, or was stale, or becomes a state written at
`now` holding at least what was left of it, so R55's window bound holds for every key whatever
the other addresses do; the zone's memory stays as sized (R57). Difference from nginx: nginx
evicts per zone and starts the next key from an empty bucket; here a key starts from its list's
debt until it has leaked.
Source: nginx `ngx_http_limit_req_module` (`limit_req_zone`, `ngx_http_limit_req_expire`); CWE-770. -/
theorem R69_limit_req_evicts :
    (∀ (rate seed : Nat) (t : Table ReqNode) (k : ClientAddr) (now burst : Nat),
      reqTry rate seed t k now burst = none ↔ burst * 1000 < reqLevel rate now (t.eff seed k)) ∧
    (∀ (rate seed : Nat) (t t' : Table ReqNode) (k : ClientAddr) (now burst e : Nat), 0 < t.size →
      reqTry rate seed t k now burst = some (e, t') →
      (t'.bucket seed k).head? = some (k, reqNodeAfter now e (t.eff seed k)) ∧
      (t.put seed (reqStale rate now) k (reqNodeAfter now e (t.eff seed k)) = none →
        ∀ x, (t.bucket seed k).getLast? = some x →
          t'.bucket seed k = (k, reqNodeAfter now e (t.eff seed k)) :: (t.bucket seed k).dropLast ∧
          t'.floor seed k = some { excess := (max (drained rate now x.2)
            (((t.floor seed k).map (drained rate now)).getD 0)), last := now }) ∧
      ∀ k', k' ≠ k →
        t'.eff seed k' = t.eff seed k' ∨ (∃ nd, t.eff seed k' = some nd ∧ reqStale rate now nd = true) ∨
        (∃ m, t'.eff seed k' = some m ∧ m.last = now ∧
          ∀ nd, t.eff seed k' = some nd → drained rate now nd ≤ m.excess)) :=
  ⟨Spec.reqTry_none_iff,
    fun rate seed t t' k now burst e hs h =>
      ⟨Spec.reqTry_head rate seed t t' k now burst e hs h,
        fun hfull x hl => Spec.reqTry_evicts rate seed t t' k now burst e hs h hfull x hl,
        fun k' hk => Spec.reqTry_other rate seed t t' k k' now burst e hs h hk⟩⟩

/-! ## Field grammar and the RFC rows of the third round -/

/-- **R70. Every field line the server writes matches the RFC's grammar, and reads back.** RFC 9110
§2.2: "A sender MUST NOT generate protocol elements that do not match the grammar defined by the
corresponding ABNF rules"; §5.1, §5.5, §5.6.2; RFC 9112 §5. Every response head (`renderHead`, the
only writer of response heads: R18, R40c, R43) is the status line, one `field-line` per field and
the empty line, and so is every request head towards an upstream (`proxyHead`): for every list of
fields, whatever bytes they hold (operator text from `add_header`, `proxy_set_header` or a
`return` URL, the client's bytes, a relayed upstream value), the name is a `token` and the value a
`field-value` without leading or trailing whitespace, and no line can be split or folded (no
`obs-fold`, which only a recipient may meet). §2.3: a recipient must parse every element as long
as the ones it generates; the server's own field parser reads every line it writes back as the
name (lower-cased) and the value, whatever their length.
Source: RFC 9110 §2.2, §2.3, §5.1, §5.5, §5.6.2; RFC 9112 §2.1, §5; CWE-113. -/
theorem R70_field_grammar :
    (∀ (code : Nat) (hs : List (Bytes × Bytes)), ∃ ls : List Bytes,
      renderHead code hs = statusLine code ++ ls.flatten ++ [13, 10] ∧ ls.length = hs.length ∧
      ∀ l ∈ ls, FieldLineRfc l) ∧
    (∀ (method target : Bytes) (fs : List (Bytes × Bytes)), ∃ ls : List Bytes,
      proxyHead method target fs = upstreamLine method target ++ ls.flatten ++ [13, 10] ∧
      ls.length = fs.length ∧ ∀ l ∈ ls, FieldLineRfc l) ∧
    (∀ f : Bytes × Bytes, renderField f = cleanName f.1 ++ [58, 32] ++ cleanValue f.2 ++ [13, 10] ∧
      parseField (cleanName f.1 ++ [58, 32] ++ cleanValue f.2) =
        some (lowerB (cleanName f.1), cleanValue f.2)) :=
  ⟨Spec.renderHead_grammar, Spec.proxyHead_grammar,
    fun f => ⟨(Spec.renderField_shape f).1, Spec.parseField_renderField f⟩⟩

/-- **R71. Weak tags for files changed this second, `Vary` on a 206, conditionals only where a
representation is selected, after the normal checks, and no connection-specific field from the
configuration.** RFC 9110 §8.8.1/§8.8.3: a tag built from a one-second modification time is only
a strong validator once that second is over: a file whose modification time is the current
second (or later) gets `W/"…"` (nginx sends it strong); an older file's uncompressed answer keeps
nginx's strong tag. §15.3.7: a 206 carries the `Vary` field the 200 to the request without `Range`
would carry (`Vary: Accept-Encoding` with `gzip_vary on` where the 200 would be compressed), for
one range and for several, besides `ETag` and `Last-Modified` (and `Date`, R43). §13.2.1: for
CONNECT, OPTIONS and TRACE, which select no representation, the conditional fields are ignored:
the answer is the same whatever fields but `Authorization` the request has; preconditions are
evaluated after the server's normal checks: routing, limits, `allow`/`deny` and `auth_basic`
read no field but `Authorization` (`serveRequest`), the in-memory preconditions are applied to
their outcome only (`condFinal` changes only a 200), and a file's only once it was selected (R37).
§7.6.1: `add_header` cannot add `Connection`, `Keep-Alive`, `TE`, `Upgrade`, `Transfer-Encoding`
or `Proxy-Connection` (`nginx -t` refuses them, R28), the upstream's are not relayed (R31), and
the server writes only `Connection` of them.
Source: RFC 9110 §7.6.1, §8.8.1, §8.8.3, §13.2.1, §15.3.7. -/
theorem R71_rfc_round3 :
    (∀ (gz : Bool) (size : Nat) (mtime now : Int), now ≤ mtime →
      fileTag (gz || sameSecond mtime now) size mtime = weakEtag (etag size mtime)) ∧
    (∀ (size : Nat) (mtime now : Int), mtime < now →
      fileTag (false || sameSecond mtime now) size mtime = etag size mtime) ∧
    (∀ (types : List (Bytes × Bytes)) (req : Request) (path : Bytes) (size : Nat) (mtime now : Int)
      (eff : Settings) (st : Nat) (hs : List (Bytes × Bytes)) (body : Option (Nat × Nat)),
      filePlan types req path size mtime now eff none = .plain st hs body →
      ∃ mime, let gz := gzipApplies eff req mime size
        let fr := fileResponse req mime size mtime now (fileTag (gz || sameSecond mtime now) size mtime)
        st = fr.status ∧
        hs = fr.headers ++ (if fr.status == 304 then fileVary gz (eff.gzipVary.getD false)
            else if fr.status == 206 then
              fileVary (gzipApplies eff (withoutRange req) mime size) (eff.gzipVary.getD false)
            else []) ++
          addFor (eff.addHeaders.getD []) fr.status ∧
        body = (if req.method == b!"HEAD" then none else fr.body)) ∧
    (∀ (types : List (Bytes × Bytes)) (req : Request) (path : Bytes) (size : Nat) (mtime now : Int)
      (eff : Settings) (m : Bytes) (sz : Nat) (hs : List (Bytes × Bytes)) (ps : List (Nat × Nat)) (sb : Bool),
      filePlan types req path size mtime now eff none = .multipart m sz hs ps sb →
      ∃ mime, ∀ f ∈ fileVary (gzipApplies eff (withoutRange req) mime size) (eff.gzipVary.getD false),
        f ∈ hs) ∧
    (∀ (h : HttpConf) (port : Nat) (tls : Bool) (sni : Option Bytes) (req : Request)
      (vars : Server → Vars) (users : Bytes → List (Bytes × Bytes)) (hs : List (Bytes × Bytes)),
      noSelection req.method = true →
      header? hs b!"authorization" = header? req.headers b!"authorization" →
      answerRequest h port tls sni { req with headers := hs } vars users =
        answerRequest h port tls sni req vars users) ∧
    (noSelection b!"CONNECT" = true ∧ noSelection b!"OPTIONS" = true ∧ noSelection b!"TRACE" = true ∧
      noSelection b!"GET" = false ∧ noSelection b!"HEAD" = false ∧ noSelection b!"POST" = false) ∧
    (∀ (h : HttpConf) (port : Nat) (req : Request) (vars : Server → Vars)
      (users : Bytes → List (Bytes × Bytes)) (hs : List (Bytes × Bytes)),
      header? hs b!"authorization" = header? req.headers b!"authorization" →
      serveRequest h port { req with headers := hs } vars users = serveRequest h port req vars users) ∧
    (∀ (h : HttpConf) (req : Request) (code : Nat) (ct body : Bytes) (ex : List (Bytes × Bytes)),
      code ≠ 200 → condFinal h req (.simple code ct body ex) = .simple code ct body ex) ∧
    (∀ n ∈ [b!"connection", b!"keep-alive", b!"te", b!"upgrade", b!"transfer-encoding",
      b!"proxy-connection"], n ∈ framingHeaders) :=
  ⟨Spec.fileTag_sameSecond, Spec.fileTag_older, Spec.filePlan_plain, Spec.filePlan_multipart_vary,
    Spec.answerRequest_noSelection, Spec.noSelection_methods, Spec.serveRequest_headers,
    fun h req code ct body ex hc => (Spec.condFinal_spec h req).2.2.2 code ct body ex hc,
    Spec.framingHeaders_connection_specific⟩

/-- **R72. A configuration cannot make a 401 without a challenge.** RFC 9110 §11.6.1, §15.5.2: a
server generating a 401 must send `WWW-Authenticate` with at least one challenge. The 401s
`auth_basic` makes carry `Basic realm=…` (R26, R32). No other source of the server's own answers
can be 401: `nginx -t` refuses `return 401` and `limit_req_status`/`limit_conn_status 401` (nginx
accepts them and sends a 401 without a challenge) and a literal `try_files … =401`; a `=` code
taken from a variable that comes to 401 (`try_files /nope $args;` with `GET /tf/?=401`) answers
500. (A 401
relayed from an upstream is the upstream's, with its own fields, R31.)
Over the whole serving loop: for every configuration whose `return`s are not 401 (`RetFree`:
every accepted configuration, and every server a connection sees), every request, file system and
limiter state whose decisions are not `refused 401`, every answer `serveRequest` gives with status
401 — an in-memory error, a listing, or an `error_page` file answering a 401, after any number of
internal redirects — carries `WWW-Authenticate: Basic realm="…"`.
Source: RFC 9110 §11.6.1, §15.5.2; nginx `return`, `limit_req_status`, `try_files`. -/
theorem R72_no_bare_401 :
    (∀ (args : List Bytes) (c : Nat) (t : Option Bytes), parseReturn args = .ok (c, t) → c ≠ 401) ∧
    (∀ c : Bytes, tryFilesCode c ≠ 401) ∧
    (∀ (d : Directive) (n : Nat), limitStatusArg d = .ok n → n ≠ 401) ∧
    (parseReturn [b!"401"] = .error "invalid return code" ∧ tryFilesCode b!"401" = 500 ∧
      parseReturn [b!"403"] = .ok (403, none)) ∧
    (∀ (h : HttpConf) (port : Nat) (req : Request) (vars : Server → Vars)
      (users : Bytes → List (Bytes × Bytes)) (o : Bytes → Option Kind),
      (∀ sv ∈ h.servers, RetFree sv) →
      (∀ sv, (vars sv).gates.req ≠ .refused 401 ∧ (vars sv).gates.conn ≠ .refused 401) →
      ((serveRequest h port req vars users).run o).Challenged) ∧
    (∀ (ds : List Directive) (cfg : Config) (w : List String), elabConfig ds = .ok (cfg, w) →
      ∀ sv ∈ cfg.http.servers, RetFree sv) ∧
    (∀ (h : HttpConf) (la : ClientAddr) (port : Nat), (∀ sv ∈ h.servers, RetFree sv) →
      ∀ sv ∈ (h.atLocal la port).servers, RetFree sv) :=
  ⟨Spec.parseReturn_not401, Spec.tryFilesCode_ne_401, Spec.limitStatusArg_ne_401,
    Spec.refused_401_vectors, Spec.serveRequest_challenged, Spec.elabConfig_no_return_401,
    Spec.atLocal_retFree⟩

/-! ## TLS on the wire -/

/-- **R73. On an `ssl` port, the wire carries exactly the HTTP bytes as TLS application data, and
ends with `close_notify`.** For every connection on an `ssl` port (a `ConnTrace` on the TLS channel,
R43), every LeanTLS connection after its handshake (not failed, sending under traffic secret `sec`
from sequence number `n`) and every wait of its reads: if what the TLS link does for the
connection's events (`linkProg`: LeanTLS's `Conn.write` for each send, `Conn.read` for each read,
`Conn.close` for the close, as `tlsLinkOf` runs them) succeeds over LeanTLS's model, then
everything it sent is protected records, each of which opens to its content and type under its
keys, such that: the application data records (type 23) carry, in order and concatenated, exactly
the bytes the connection's HTTP layer sent (`txData .tls es`), before and after any KeyUpdate; every
other record before the last is a KeyUpdate that LeanTLS sent itself (before a key reaches its
usage limit, RFC 9846 §5.5, or answering the peer, §4.7.3); and the last record is close_notify,
whenever every write was below 2^37 bytes, the key had a record to spare after the handshake and
the epoch limit of KeyUpdates was not reached (otherwise nothing follows the records above). The
link's send, close and read are exactly LeanTLS's `writeOp`, `closeOp` (the socket is shut down
only after it) and `Conn.read`, run by LeanTLS's interpreter on the connection's effects.
Trusted: LeanTLS's socket effects behave as its model (see "Outside this contract", 1).
Source: RFC 9112 §9.7, §9.8; RFC 9846 §5.1, §5.5, §4.7.3, §6.1. primary-spec -/
theorem R73_tls_wire :
    (∀ (cx : Shell.Ctx) (sc : Bytes) (sni : Option Bytes) (p : Bytes) (es : List Ev),
      ConnTrace cx .tls sc sni p es →
      ∀ (wait : Nat → Nat) (kl : Nat) (sec : ByteArray) (n : Nat) (w w' : LeanTLS.Model.World),
      w.st.failed = false → w.st.wr = some (LeanTLS.Model.dirAt sec kl n) →
      LeanTLS.Model.run (linkProg wait 0 es) w = (.ok (), w') →
      ∃ (body tail : List WRec),
        LeanTLS.Model.flat w'.out = LeanTLS.Model.flat w.out ++ wireOf kl (body ++ tail) ∧
        (∀ r ∈ body ++ tail, LeanTLS.Record.openRecord (LeanTLS.TLS13.trafficKeys r.sec kl).key
          (LeanTLS.TLS13.trafficKeys r.sec kl).iv r.seq ((r.bytes kl).extract 0 5)
          ((r.bytes kl).extract 5 (r.bytes kl).size) = some (r.c, r.ty)) ∧
        appData body = txData .tls es ∧ (∀ r ∈ body, r.ty = 23 ∨ IsKU r) ∧
        (tail = [] ∨ ∃ s q, tail = [⟨s, q, 21, LeanTLS.alertBody 0⟩]) ∧
        ((∀ b, Ev.send .tls b ∈ es → b.size < 2 ^ 37) → n < LeanTLS.keyRecordLimit →
          w'.st.kuSent < LeanTLS.maxKeyUpdates → tail ≠ [])) ∧
    (∀ (t : LeanTLS.Server.Conn) (sd : Std.Async.Async Unit) (lim : Nat → Std.Async.Async Unit),
      (∀ b, (tlsLinkOf t sd lim).send b = (LeanTLS.writeOp b).interp t.effects) ∧
      (tlsLinkOf t sd lim).close = (do LeanTLS.closeOp.interp t.effects; sd) ∧
      (∀ ms, (tlsLinkOf t sd lim).recv ms = t.read ms)) :=
  ⟨Spec.tls_wire, fun t sd lim =>
    ⟨Spec.tlsLinkOf_send t sd lim, Spec.tlsLinkOf_close t sd lim, Spec.tlsLinkOf_recv t sd lim⟩⟩

/-! ## Lengths and authorities the server generates -/

/-- **R74. Every request target the server sends upstream is one it would read itself.** RFC 9110
§2.3: a recipient must be able to read protocol elements as long as those it generates. The
server reads request targets of at most `maxTarget` (8192) bytes (414 beyond). For every
configuration, request, file system and limiter state, a target `serveRequest` forwards to an
upstream is at most `maxTarget` bytes: strict percent-encoding of the routed path can make it
longer than the client's, and such a request is answered 414 instead of forwarded (nginx forwards
it). (Field lines the server writes read back at any length, R70.)
Source: RFC 9110 §2.3; RFC 9112 §3. -/
theorem R74_proxy_target_len :
    (∀ (h : HttpConf) (port : Nat) (req : Request) (vars : Server → Vars)
      (users : Bytes → List (Bytes × Bytes)) (o : Bytes → Option Kind) (up : Upstream) (t m : Bytes)
      (fb : Bool) (adds sets : List (Bytes × Bytes)) (vs : Vars),
      (serveRequest h port req vars users).run o = .proxy up t m fb adds sets vs →
      t.length ≤ maxTarget) ∧
    (∀ (head : Bytes) (r : Request), parseRequest head = .ok r → r.target.length ≤ maxTarget) :=
  ⟨Spec.serveRequest_proxy_len, Spec.parseRequest_target_bound⟩

/-- **R75. The upstream `Host` is the configured upstream's or a valid authority.** RFC 9112
§3.2: the `Host` a client sends is the authority of the target URI. For every forwarded request,
the one `Host` field of the upstream request (R36) is the configured upstream's (`proxy_pass`
host and port, the authority of the URI the request goes to) or a `proxy_set_header Host` value
that is a valid authority (`hostOk`: a reg-name or bracketed IPv6 literal with an optional port,
the rule applied to clients' `Host`); a value that expands to anything else (empty, a wildcard
server name, a client's `Host` with a space) is replaced by the configured one.
Source: RFC 9112 §3.2; RFC 3986 §3.2; nginx `proxy_set_header`. -/
theorem R75_upstream_host :
    ∀ (pseudo : Bytes) (minor : Nat) (method host : Bytes) (hs : List (Bytes × Bytes))
      (bodyLen : Nat) (look : Bytes → Option Bytes) (sets fs : List (Bytes × Bytes)),
      proxyPlan pseudo minor method host hs bodyLen look sets = .forward fs →
      ∃ v, fs.filter (fun f => wireName f.1 == b!"host") = [(b!"Host", v)] ∧
        (v = host ∨ hostOk v = true) :=
  Spec.proxyPlan_host_valid

/-! ## The certificate of a connection -/

/-- **R76. A certificate is only chosen from a server listening on the connection's address and
port.** nginx takes the servers whose `listen` matches the local address and port a connection was
accepted on, and only among them looks at the SNI name or the default server. For every
configuration, local address `la` (what `getsockname` reports for the connection; `unknown` if it
could not be read), port and SNI name, the TLS identity of a handshake (`pickIdentityAt`, which the
shell runs over the whole configuration with each server's certificate by its index) is the
identity of a configured server with a `listen` on that port that names `la` (IPv4-mapped IPv6 read
as IPv4), or names every address while no server names `la` on that port. So the certificate of a
`listen 127.0.0.1:443 ssl` server is never sent on a connection to another address, whatever SNI
name the client sends. Among those servers, the server `certServer` picks (the SNI name's, or the
default without SNI) gives its own certificate when it has one. When every `listen` on the port is
for every address, the choice is `pickIdentityBy`'s over the whole configuration. Trusted (not
proved): that the shell passes the accepted socket's local address and port.
Source: nginx "How nginx processes a request", `listen`, `ssl_certificate`, `server_name`;
CWE-668. primary-spec -/
theorem R76_cert_local_address :
    (∀ {α : Type} (ident : Nat → Option α) (servers : List Server) (la : ClientAddr)
      (port : Nat) (sni : Option Bytes) (i : α),
      pickIdentityAt ident servers la port sni = some i →
      ∃ s0 ∈ servers, ident s0.idx = some i ∧ ∃ l ∈ s0.listens, l.port = port ∧
        ((la.unmapped ≠ .unknown ∧ listenAddr l = some la.unmapped) ∨
         (listenAddr l = none ∧ ∀ s' ∈ servers, ∀ l' ∈ s'.listens, l'.port = port →
            la.unmapped = .unknown ∨ listenAddr l' ≠ some la.unmapped))) ∧
    (∀ {α : Type} (ident : Nat → Option α) (servers : List Server) (la : ClientAddr)
      (port : Nat) (sni : Option Bytes) (sv : Server) (i : α),
      certServer (localServers servers la port) port sni = some sv → ident sv.idx = some i →
      pickIdentityAt ident servers la port sni = some i) ∧
    (∀ {α : Type} (ident : Nat → Option α) (servers : List Server) (la : ClientAddr)
      (port : Nat) (sni : Option Bytes),
      (∀ s ∈ servers, ∀ l ∈ s.listens, l.port = port → listenAddr l = none) →
      pickIdentityAt ident servers la port sni =
        pickIdentityBy (fun sv => ident sv.idx) servers port sni) :=
  ⟨fun ident servers la port sni i hp => Spec.pickIdentityAt_local ident servers la port sni i hp,
    fun ident servers la port sni sv i hc hi =>
      Spec.pickIdentityAt_cert ident servers la port sni sv i hc hi,
    fun ident servers la port sni hw => Spec.pickIdentityAt_wildcard ident servers la port sni hw⟩

/-! ## What the shell sends for each decision -/

/-- **R77. Each decided answer is sent by the function the specs are about.** For every effect
monad (the server's own `IO` one and the model of R43–R45 alike), every connection context,
request and body, the shell's `sendAnswer` sends the answer `answerRequest` decided (R43) as
follows: a file answer by `sendFile` (which sends its bytes with `sendFileRange`, R44) with
exactly the decided path, size, modification time, settings and error status; a directory
listing of exactly the decided directory, rendered by `autoindexPage` (R23); and a proxied
request by `proxyRequest` (R45) with exactly the decided upstream, target, method and header
changes, with the request's body only when it is to be forwarded. So the guarantees about which
file is served, which folder is listed and where a request is forwarded (R7, R11, R14, R17, R39)
reach what the connection sends: a shell that sent another file, listed another folder or
forwarded elsewhere would not satisfy this.
Source: nginx `root`, `alias`, `autoindex`, `proxy_pass`; CWE-22, CWE-284. primary-spec -/
theorem R77_dispatch :
    ∀ {m : Type → Type} [Monad m] [MonadExcept IO.Error m] (o : Shell.Ops m) (cx : Shell.Ctx)
      (c : Shell.Link m) (req : Request) (body : ByteArray),
      (∀ path size mtime eff err,
        Shell.sendAnswer o cx c req body (.file path size mtime eff err) =
          Shell.sendFile o cx c req path size mtime eff err) ∧
      (∀ dir uri code ex,
        Shell.sendAnswer o cx c req body (.listing dir uri code ex) = (do
          let es ← o.listDir dir
          Shell.sendSimple o cx c (req.method == b!"HEAD")
            (keepAfter cx.http.keepaliveTimeout req code true) code b!"text/html"
            (autoindexPage uri es) ex)) ∧
      (∀ up target method fwd adds sets pv,
        Shell.sendAnswer o cx c req body (.proxy up target method fwd adds sets pv) =
          Shell.proxyRequest o cx c req (if fwd then body else .empty) up target method adds sets pv) := by
  intro m _ _ o cx c req body
  exact ⟨fun _ _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ _ _ _ => rfl⟩

end LeanNginx.Requirements
