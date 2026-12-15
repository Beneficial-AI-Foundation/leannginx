import LeanNginx.Auth
import LeanNginx.Response
import LeanNginx.Chunked
import Std.Net.Addr
/-!
# Serving a request (pure)

What the IO shell (`Main.lean`) used to decide itself, as pure functions with specs in
`LeanNginx/SpecServe.lean`:

* `serveRequest`: the whole answer to one request, following internal redirects (index files,
  `try_files` fallbacks) and `error_page` hops, at most `maxHops` times. Like `route`, it is a stat
  program (`SStep`); the shell answers its `stat` questions once (`Main.runServe`) and gets a
  `Final`: what to send, never a decision left to make.
* `answerRequest`: what the shell runs: 421 for a misdirected request (`misdirected`: the
  certificate's server is not the host's, or an `https://` target without TLS), else
  `serveRequest` with the preconditions of `return` texts and listings (`condFinal`).
* `filePlan`, `gzipHeaders`: status, headers and byte range of a file answer (preconditions,
  ranges, gzip; a 304 carries the 200's `ETag` and `Vary`).
* Redirects: the `Location` is sent as routing produced it (a relative path, or the configured
  text), never built from the request's `Host` (issue #8).
* `frame`: where a request ends in the receive buffer (head, `Content-Length` body, the next
  request; a chunked body is handed to `chunkFeed`, `LeanNginx/Chunked.lean`; `tooLargeCode`: 414 or 431 for a head that is too large), and `keepAfter`/`connHeader`: whether the connection stays open, and the
  `Connection` header that says so.
* `connStep`, `chunkNext`: the connection loop's every decision (read more, answer, where the next
  request starts, refuse and close); `Main.connLoop` only does the I/O around them.
* `clientOf`, `requestVars`, `userTable`/`usersFor`, `pickIdentityBy`: the values the shell obtains
  from outside (the peer's address, `$server_name`, the user files, the TLS identity).
* `logEscape`, `accessLine`, `cycleLogLine`: log lines that cannot be forged by request bytes.
-/
namespace LeanNginx

/-! ## Headers every response carries -/

/-- `Server` and `Date` (the date is formatted by the shell's clock, `httpDate`). -/
def baseHeaders (tokens : Bool) (date : Bytes) : List (Bytes × Bytes) :=
  [(b!"Server", serverName tokens), (b!"Date", date)]

/-- `Connection: keep-alive` when the connection stays open, else `Connection: close`. -/
def connHeader (keep : Bool) : Bytes × Bytes :=
  (b!"Connection", if keep then b!"keep-alive" else b!"close")

/-- `add_header` applies to these codes (nginx without `always`). -/
def addHeaderCodes : List Nat := [200, 201, 204, 206, 301, 302, 303, 304, 307, 308]

/-- The `add_header` fields of `eff` that a response with status `code` carries. -/
def addFor (adds : List (Bytes × Bytes)) (code : Nat) : List (Bytes × Bytes) :=
  if addHeaderCodes.contains code then adds else []

/-- `Allow: GET, HEAD` on a 405 (RFC 9110 §15.5.6 requires it on every 405). -/
def allowFor (code : Nat) : List (Bytes × Bytes) :=
  if code == 405 then [(b!"Allow", b!"GET, HEAD")] else []

/-! ## Keep-alive -/

/-- Statuses after which the request stream is in doubt; nginx closes the connection. -/
def closesStream : List Nat := [400, 408, 413, 414, 431, 500, 501, 505]

/-- Does the connection stay open after answering `code` to `req`? Only if keep-alive is on
(`keepalive_timeout` is not 0), the client asked for it (RFC 9112 §9.3), the status leaves the
stream in order, and the whole response was framed (`complete`: the client can tell where it ends
and the server sent all of it). -/
def keepAfter (kaTimeout : Nat) (req : Request) (code : Nat) (complete : Bool) : Bool :=
  kaTimeout != 0 && req.keepAlive && !closesStream.contains code && complete

/-! ## Request framing (RFC 9112 §2.2, §6) -/

/-- The largest request head, in bytes (431 beyond). -/
def maxHead : Nat := 32768

/-- With `client_max_body_size 0` (nginx: no limit) bodies are still held in memory here, so they
are capped at 64 MiB. -/
def maxBodyBuffered : Nat := 67108864

/-- The body limit of the `http` level: `client_max_body_size` (default 1 MiB; 0 means
`maxBodyBuffered`). -/
def bodyLimit (h : HttpConf) : Nat :=
  match h.s.maxBody with
  | some 0 => maxBodyBuffered
  | some n => n
  | none => 1048576

def isNL (c : UInt8) : Bool := c == 10 || c == 13

/-- The first position at or after `i` that is not CR or LF (RFC 9112 §2.2: a server SHOULD
ignore empty lines received before a request line). -/
def skipNL (b : ByteArray) (i : Nat) : Nat :=
  if h : i < b.size then
    if isNL (b.get! i) then skipNL b (i + 1) else i
  else i
termination_by b.size - i

/-- What the receive buffer holds. Positions are byte offsets into the buffer. -/
inductive Frame where
  /-- No complete head yet; the next scan may start at `scanned` (no head ends before it). -/
  | needHead (scanned : Nat)
  /-- The head is longer than `maxHead`: answer 431 and close. -/
  | tooLarge
  /-- The head (bytes `start` to `stop`) does not parse: answer `code` and close. -/
  | bad (code : Nat) (start stop : Nat)
  /-- The body is longer than the limit: answer 413 and close. -/
  | tooBig (req : Request)
  /-- The head is complete, the body (starting at `bodyStart`) is not. -/
  | needBody (req : Request) (bodyStart : Nat)
  /-- A whole request: the head is `[headStart, headEnd)`, the body `[bodyStart, bodyEnd)`, and
  the next request starts at `bodyEnd`. -/
  | ready (req : Request) (headStart headEnd bodyStart bodyEnd : Nat)
  /-- The head `[headStart, headEnd)` of a request whose body is chunked (`req.chunked`): the body
  starts at `bodyStart` and is read with `chunkFeed` (from `ChunkSt.start`, under the same limit);
  the next request starts where it says the body ends. -/
  | chunked (req : Request) (headStart headEnd bodyStart : Nat)
  deriving Inhabited

/-- Frame the buffer: skip leading empty lines, find the first empty line at or after
`scanFrom`, parse the head, and frame the body by `Content-Length`, or hand a chunked body to
`chunkFeed` (`.chunked`). -/
def frame (buf : ByteArray) (scanFrom maxBody : Nat) : Frame :=
  let s := skipNL buf 0
  match findHeadEndFrom buf (max s scanFrom) with
  | none => if buf.size > maxHead then .tooLarge else .needHead (max s (buf.size - 2))
  | some (he, bs) =>
    if he > maxHead then .tooLarge
    else match parseRequest (buf.extract s he).data.toList with
      | .error code => .bad code s he
      | .ok req =>
        if req.chunked then .chunked req s he bs
        else if req.contentLength > maxBody then .tooBig req
        else if buf.size < bs + req.contentLength then .needBody req bs
        else .ready req s he bs (bs + req.contentLength)

/-- The position of the first LF at or after `i`, or the buffer's size. -/
def lineEnd (b : ByteArray) (i : Nat) : Nat :=
  if i < b.size then
    if b.get! i == 10 then i else lineEnd b (i + 1)
  else b.size
termination_by b.size - i

/-- A request line that already decides the answer, before the head is complete: when the first
line (after leading empty lines) has arrived whole and `requestLineError` refuses it, the status
and the line's byte range. The shell asks this while `frame` says `needHead`, so a client that
sends `GET /x` and a line end (HTTP/0.9), or any unusable request line, gets its 400/414/505 at
once and not after `client_header_timeout`. -/
def earlyReject (buf : ByteArray) : Option (Nat × Nat × Nat) :=
  let s := skipNL buf 0
  let e := lineEnd buf s
  if e < buf.size then
    (requestLineError (stripCR (buf.extract s e).data.toList)).map fun code => (code, s, e)
  else none

/-- The status for a head longer than `maxHead` (`Frame.tooLarge`): 414 URI Too Long when the
request line itself (after leading empty lines, up to its LF or the end of what was read) is longer
than `maxTarget`, since then it is the target that is too long (RFC 9112 §3); otherwise 431
(the header fields are). -/
def tooLargeCode (buf : ByteArray) : Nat :=
  let s := skipNL buf 0
  if lineEnd buf s - s > maxTarget then 414 else 431

/-- The status a verdict that ends the connection answers with (the shell then closes). -/
def Frame.rejectCode : Frame → Option Nat
  | .tooLarge => some 431
  | .bad code _ _ => some code
  | .tooBig _ => some 413
  | _ => none

/-! ## The connection loop, one step at a time (RFC 9112 §6.3, §9.3)

`Main.connLoop` only does I/O around `connStep`: it reads while the step says `readHead` or
`readBody`, answers `serve`, feeds `chunked` to `chunkNext`, sends `refuse` and closes. Every
position (where the body starts and ends, where the next request starts) is computed here. -/

/-- nginx's `client_header_timeout` (60 s): the whole head of a connection's first request must
arrive within it. -/
def clientHeaderTimeoutMs : Nat := 60000

/-- nginx's `client_body_timeout` (60 s): each read of a request body must finish within it. -/
def clientBodyTimeoutMs : Nat := 60000

/-- nginx's `send_timeout` (60 s), per write call (see `Main.sendW`). -/
def sendTimeoutMs : Nat := 60000

/-- The deadline for a whole request head: `client_header_timeout` for a connection's first
request; for a later one on a kept-alive connection, `keepalive_timeout` counted from the end of
the previous answer (idle time and the head together). -/
def headTimeoutMs (h : HttpConf) (first : Bool) : Nat :=
  if first then clientHeaderTimeoutMs else h.keepaliveTimeout * 1000

/-- The request line of a head, for the access log (at most 8192 bytes are looked at). -/
def firstLine (h : ByteArray) : Bytes :=
  (headLines (h.extract 0 (min h.size 8192)).data.toList).headD []

/-- What the connection loop does next with the bytes it holds. -/
inductive ConnStep where
  /-- No complete head yet: read more (until the head deadline) and step again, scanning for the
  end of the head from `scan`. -/
  | readHead (scan : Nat)
  /-- The head of `req` is complete, its `Content-Length` body is not: send `100 Continue` if
  `req.wants100Continue`, read until the buffer holds `need` bytes, then step again from 0. -/
  | readBody (req : Request) (need : Nat)
  /-- Answer `req` with `body`; the log shows `line`. If the answer keeps the connection open,
  the next request starts with `rest`, and nothing else. -/
  | serve (req : Request) (line : Bytes) (body rest : ByteArray)
  /-- `req`'s body is chunked: feed `piece` (the bytes after the head) and what follows to
  `chunkNext`, which says where the body ends. -/
  | chunked (req : Request) (line : Bytes) (piece : ByteArray)
  /-- Answer `code` with nginx's error page (no body when `headOnly`, a HEAD request), log it with
  `line` and `req`, and close the connection. -/
  | refuse (code : Nat) (headOnly : Bool) (req : Option Request) (line : Bytes)
  deriving Inhabited

/-- One step of the connection loop on the receive buffer `buf` (scanning for the end of the head
from `scan`; `maxBody` is `client_max_body_size`): `frame`'s verdict, with `earlyReject` for a
request line that is refused before the head is complete, `tooLargeCode` for a head over
`maxHead`, and the body and the rest of the buffer cut at the positions `frame` found. -/
def connStep (buf : ByteArray) (scan maxBody : Nat) : ConnStep :=
  match frame buf scan maxBody with
  | .needHead k =>
    match earlyReject buf with
    | some (code, s, e) => .refuse code false none (firstLine (buf.extract s e))
    | none => .readHead k
  | .tooLarge => .refuse (tooLargeCode buf) false none []
  | .bad code s e => .refuse code false none (firstLine (buf.extract s e))
  | .tooBig req => .refuse 413 (req.method == b!"HEAD") (some req) []
  | .needBody req bs => .readBody req (bs + req.contentLength)
  | .ready req hs he bs be =>
    .serve req (firstLine (buf.extract hs he)) (buf.extract bs be) (buf.extract be buf.size)
  | .chunked req hs he bs => .chunked req (firstLine (buf.extract hs he)) (buf.extract bs buf.size)

/-- After a piece of a chunked request body. -/
inductive ChunkNext where
  /-- More is needed: read the next piece (within `client_body_timeout`) and continue from this
  decoder state and decoded count. -/
  | more (st : ChunkSt) (total : Nat)
  /-- The body ended in this piece; the next request starts with `rest`. -/
  | done (rest : ByteArray)
  /-- Refused (400 malformed, 413 too large); the connection is closed. -/
  | refuse (code : Nat)
  deriving Inhabited

/-- Feed one piece of a chunked request body (`chunkFeed`): what to do next, and the data bytes
the piece decoded. -/
def chunkNext (limit : Nat) (st : ChunkSt) (total : Nat) (piece : ByteArray) : ChunkNext × Bytes :=
  match chunkFeed limit st total piece.data.toList with
  | (.done used, out) => (.done (piece.extract used piece.size), out)
  | (.bad, out) => (.refuse 400, out)
  | (.tooBig, out) => (.refuse 413, out)
  | (.more st' t', out) => (.more st' t', out)

/-! ## Internal redirects and `error_page` -/

/-- What to send, once routing (with every internal redirect) is over. -/
inductive Final where
  /-- An in-memory response, sent with `simpleWire` (status, `Content-Type`, body, extra headers
  after the content headers). -/
  | simple (code : Nat) (ctype : Bytes) (body : Bytes) (extra : List (Bytes × Bytes))
  /-- The file at `path` (`stat`ed with this size and mtime), for a location with settings `eff`.
  `err = some (code, extra)`: it is the `error_page` of `code`, sent with that status and the
  error's extra headers. -/
  | file (path : Bytes) (size : Nat) (mtime : Int) (eff : Settings)
      (err : Option (Nat × List (Bytes × Bytes)))
  /-- A directory listing of `dir` for the path `uri`. -/
  | listing (dir : Bytes) (uri : Bytes) (code : Nat) (extra : List (Bytes × Bytes))
  /-- `return 444`: close without answering. -/
  | close
  /-- Proxy to `up` with this target and method; the client's body is forwarded only on the first
  hop (`error_page` switches to GET); `adds` are the location's `add_header` fields, `sets` its
  effective `proxy_set_header` entries (values unexpanded) and `vars` the hop's variables to
  expand them with (`proxyPlan`). -/
  | proxy (up : Upstream) (target : Bytes) (method : Bytes) (forwardBody : Bool)
      (adds : List (Bytes × Bytes)) (sets : List (Bytes × Bytes)) (vars : Vars)
  /-- More than `maxHops` internal redirects (an `error_page` or `try_files` cycle): answer
  `cycleFinal` and log `cycleLogLine uri`. -/
  | cycle (uri : Bytes)
  /-- Hop `hop` has limits `ask` that are not decided yet: the shell asks the limiter
  (`limitDecide`) and runs the request again with the decision (`Vars.gates`). -/
  | limit (ask : LimitAsk) (hop : Nat)
  deriving Inhabited

/-- The action whose content a final answer hands out (a file, a listing, an upstream). -/
def Final.source : Final → Option Action
  | .file p size mtime _ _ => some (.file p size mtime)
  | .listing dir _ _ _ => some (.autoindex dir)
  | .proxy up t _ _ _ _ _ => some (.proxy up t)
  | _ => none

/-- An error answer: nginx's page for `code`. -/
def errorFinal (h : HttpConf) (code : Nat) (extra : List (Bytes × Bytes)) : Final :=
  .simple code (errorBody code h.serverTokens).1 (errorBody code h.serverTokens).2 extra

/-- The answer after an internal redirection cycle. -/
def cycleFinal (h : HttpConf) : Final := errorFinal h 500 []

/-- Stat programs whose answer is a `Final`. -/
inductive SStep where
  | done (f : Final)
  | stat (path : Bytes) (k : Option Kind → SStep)
  deriving Inhabited

def SStep.run (o : Bytes → Option Kind) : SStep → Final
  | .done f => f
  | .stat p k => (k (o p)).run o

/-- Run a routing program, then continue with its action. -/
def Step.andThen : Step → (Action → SStep) → SStep
  | .done a, f => f a
  | .stat p k, f => .stat p fun r => (k r).andThen f

/-- The host a request is answered for (`$host`): the request's, else the server's first real
name, else `localhost`. -/
def hostFor (req : Request) (sv : Server) : Bytes :=
  req.host.getD ((sv.names.find? (fun n => !n.isEmpty && n != b!"_")).getD b!"localhost")

/-- Everything a request's routing depends on besides the path being routed. -/
structure ServeCtx where
  h : HttpConf
  sv : Server
  req : Request
  /-- `$request_uri`, `$host`, `$remote_addr`, …; `uri`, `args` and `request_method` are set per
  hop. -/
  v0 : Vars
  /-- The port the request came in on. -/
  port : Nat
  users : Bytes → List (Bytes × Bytes)
  authz : Option Bytes

def ServeCtx.loc (c : ServeCtx) (np : NPath) : Location :=
  (selectLocation c.sv.locations np.uri).getD defaultLocation

def ServeCtx.eff (c : ServeCtx) (np : NPath) : Settings := effective c.h c.sv (c.loc np)

/-- The variables of one hop (with the regex captures of the hop's location, `locCaps`). -/
def ServeCtx.vars (c : ServeCtx) (np : NPath) (query : Option Bytes) (method : Bytes) : Vars :=
  { c.v0 with uri := np.uri, args := query.getD [], method, caps := locCaps (c.loc np) np.uri }

/-- The routing program of one hop: `routeAuth` on the hop's path, with the hop's method and
query and the request's own credentials. -/
def ServeCtx.hop (c : ServeCtx) (np : NPath) (query : Option Bytes) (method : Bytes) : Step :=
  routeAuth c.h c.sv { c.req with method, query } (c.vars np query method) np c.users c.authz

/-- The limits a hop applies: its location's effective `limit_req`/`limit_conn` lists and
statuses, none when a `return` answers (nginx runs `return` in the rewrite phase, before the
limits, which run before `allow`/`deny` and `auth_basic`). -/
def Settings.limitAsk (s : Settings) : LimitAsk :=
  { reqs := s.limitReqs.getD [], reqStatus := s.limitReqStatus.getD 503,
    conns := s.limitConns.getD [], connStatus := s.limitConnStatus.getD 503 }

def ServeCtx.limits (c : ServeCtx) (np : NPath) : LimitAsk :=
  if c.sv.ret.isNone && (c.loc np).ret.isNone then (c.eff np).limitAsk else {}

/-- What hop `n` on path `np` does about limits. -/
def ServeCtx.gate (c : ServeCtx) (np : NPath) (n : Nat) : GateAt := gateAt c.v0.gates (c.limits np) n

/-- The routing program of hop `n`: the refusal status when its limit refused the request (no
`allow`/`deny`, `auth_basic` or file is looked at), else `hop`. -/
def ServeCtx.hopAt (c : ServeCtx) (np : NPath) (query : Option Bytes) (method : Bytes) (n : Nat) : Step :=
  match c.gate np n with
  | .refuse code => .done (.error code)
  | _ => c.hop np query method

/-- After one hop: a final answer, or the next hop's path, query, method and pending error. -/
inductive Hop where
  | final (f : Final)
  | again (np : NPath) (query : Option Bytes) (method : Bytes)
      (err : Option (Nat × List (Bytes × Bytes)))

/-- What one hop's action means. `err` is the error an `error_page` hop is answering (with its
extra headers); only the first error is redirected, a second one answers the first error's code
(nginx: no recursive `error_page`). An `error_page` hop is a GET (HEAD stays HEAD). -/
def hopOf (c : ServeCtx) (np : NPath) (query : Option Bytes) (method : Bytes)
    (err : Option (Nat × List (Bytes × Bytes))) : Action → Hop
  | .internal np' q => .again np' (q <|> query) method err
  | .error code =>
    let eff := c.eff np
    match err, (eff.errorPages.getD []).lookup code with
    | none, some page =>
      let ex := errorExtraHeaders eff code
      if isPrefixB b!"http://" page || isPrefixB b!"https://" page then
        .final (.simple 302 b!"text/html" (errorPage 302 c.h.serverTokens) [(b!"Location", page)])
      else match internalTarget page with
        | some (np', q) => .again np' q (if method == b!"HEAD" then method else b!"GET") (some (code, ex))
        | none => .final (errorFinal c.h code (ex ++ addFor (eff.addHeaders.getD []) code))
    | some (orig, ex), _ => .final (errorFinal c.h orig ex)
    | none, none =>
      .final (errorFinal c.h code (errorExtraHeaders eff code ++ addFor ((c.eff np).addHeaders.getD []) code))
  | .file p size mtime => .final (.file p size mtime (c.eff np) err)
  | .autoindex dir =>
    match err with
    | none => .final (.listing dir np.uri 200 (addFor ((c.eff np).addHeaders.getD []) 200))
    | some (code, ex) => .final (.listing dir np.uri code ex)
  | .redirect code loc =>
    .final (.simple code b!"text/html" (errorPage code c.h.serverTokens)
      ((b!"Location", loc) ::
        (allowFor code ++ addFor ((c.eff np).addHeaders.getD []) code)))
  | .text code t =>
    .final (.simple code (mimeFor c.h.types ((c.eff np).defaultType.getD b!"text/plain") np.uri) t
      (allowFor code ++ addFor ((c.eff np).addHeaders.getD []) code))
  | .close => .final .close
  | .proxy up t => .final (.proxy up t method err.isNone ((c.eff np).addHeaders.getD [])
      ((c.eff np).proxyHeaders.getD []) (c.vars np query method))

/-- Follow internal redirects for at most `fuel` hops; then `.cycle`. -/
def serveLoop (c : ServeCtx) : Nat → NPath → Option Bytes → Bytes → Option (Nat × List (Bytes × Bytes)) → SStep
  | 0, np, _, _, _ => .done (.cycle np.uri)
  | fuel + 1, np, query, method, err =>
    if c.gate np (fuel + 1) = .ask then .done (.limit (c.limits np) (fuel + 1))
    else (c.hopAt np query method (fuel + 1)).andThen fun a =>
      match hopOf c np query method err a with
      | .final f => .done f
      | .again np' q m e => serveLoop c fuel np' q m e

/-- nginx's limit on internal redirects. -/
def maxHops : Nat := 10

/-- The answer to a request: pick the server (500 if none listens on the port), normalise the
path (400 if it does not), and follow at most `maxHops` hops. `vars sv` gives the request's
variables for server `sv`. -/
def serveRequest (h : HttpConf) (port : Nat) (req : Request) (vars : Server → Vars)
    (users : Bytes → List (Bytes × Bytes)) : SStep :=
  match selectServer h.servers port req.host with
  | none => .done (errorFinal h 500 [])
  | some sv =>
    match normalizePath req.path with
    | none => .done (errorFinal h 400 [])
    | some np =>
      serveLoop { h, sv, req, v0 := vars sv, port, users, authz := header? req.headers b!"authorization" }
        maxHops np req.query req.method none

/-! ## File answers -/

/-- `Content-Type`, `Last-Modified` (`lm`), `ETag` (`tag`, the weak one of a compressed answer),
`Content-Encoding: gzip` and `Content-Length` of the compressed bytes, and `Vary: Accept-Encoding`
with `gzip_vary on`. -/
def gzipHeaders (mime lm tag : Bytes) (zsize : Nat) (vary : Bool) : List (Bytes × Bytes) :=
  [(b!"Content-Type", mime), (b!"Last-Modified", lm), (b!"ETag", tag),
   (b!"Content-Encoding", b!"gzip"), (b!"Content-Length", decDigits zsize)] ++
  (if vary then [(b!"Vary", b!"Accept-Encoding")] else [])

/-- How to answer with a file. -/
inductive FilePlan where
  /-- Compress the whole file at `level`; the headers are `headers zsize` for `zsize`
  compressed bytes; status 200; the compressed bytes follow when `sendBody` (not HEAD). -/
  | gzip (level : Nat) (headers : Nat → List (Bytes × Bytes)) (sendBody : Bool)
  /-- Status, headers, and the `(offset, length)` of the file to send (`none`: no body). -/
  | plain (status : Nat) (headers : List (Bytes × Bytes)) (body : Option (Nat × Nat))
  /-- nginx's error page for `code` (a failed precondition, 412, or an unsatisfiable range, 416),
  in memory, with these fields after its content fields (the 416's `Content-Range`). -/
  | page (code : Nat) (extra : List (Bytes × Bytes))
  /-- 206 with several parts (`multipart/byteranges`): the representation's type `mime` and size,
  the fields besides `Content-Type` and `Content-Length`, the parts `(first, last)`; the body
  follows when `sendBody` (not HEAD). `multipartAnswer` builds the rest from the parts' bytes. -/
  | multipart (mime : Bytes) (size : Nat) (headers : List (Bytes × Bytes)) (parts : List (Nat × Nat))
      (sendBody : Bool)

/-- The entity tag of a file's 200: weak when it is compressed (RFC 9110 §8.8.3, as nginx), or
when the file changed in the current second (`sameSecond`). -/
def fileTag (gz : Bool) (size : Nat) (mtime : Int) : Bytes :=
  if gz then weakEtag (etag size mtime) else etag size mtime

/-- Did the file change in the second the answer is made (or later)? Its modification time has a
one-second resolution, so another change in that second could keep the size and the time: the
tag built from them is then not a strong validator (RFC 9110 §8.8.1) and is sent weak (nginx sends
it strong). -/
def sameSecond (mtime now : Int) : Bool := decide (now ≤ mtime)

/-- The request without its `Range` fields: the request whose 200 a 206 answers for. -/
def withoutRange (req : Request) : Request :=
  { req with headers := req.headers.filter (·.1 != b!"range") }

/-- The `Vary` field of a file's 200: `Vary: Accept-Encoding` when it is compressed and
`gzip_vary` is on. -/
def fileVary (gz vary : Bool) : List (Bytes × Bytes) :=
  if gz && vary then [(b!"Vary", b!"Accept-Encoding")] else []

/-- The plan of a file answer `fr` sent as it is: its status, its fields, the `Vary` of the 200
for a 304 (`vary`) or a 206 (`vary206`: the `Vary` the 200 to the request without `Range` has,
RFC 9110 §15.3.7), the `add_header` fields for its status, and its byte range unless the request
is HEAD. -/
def plainPlan (fr : FileResp) (vary vary206 adds : List (Bytes × Bytes)) (head : Bool) : FilePlan :=
  .plain fr.status (fr.headers ++ (if fr.status == 304 then vary else if fr.status == 206 then vary206
      else []) ++ addFor adds fr.status)
    (if head then none else fr.body)

/-- The answer for a file at time `now`: an `error_page` file gets the error's status and extra
headers; a normal one gets `fileResponse` (preconditions, ranges), gzip when `gzipApplies`, and
`add_header`. The entity tag (weak for a compressed answer) and `Vary` are decided before the
preconditions, so a 304 carries the ones the 200 would (RFC 9110 §15.4.5). HEAD gets no body. -/
def filePlan (types : List (Bytes × Bytes)) (req : Request) (path : Bytes) (size : Nat)
    (mtime now : Int) (eff : Settings) (err : Option (Nat × List (Bytes × Bytes))) : FilePlan :=
  let mime := mimeFor types (eff.defaultType.getD b!"text/plain") path
  let head := req.method == b!"HEAD"
  let adds := eff.addHeaders.getD []
  match err with
  | some (code, ex) =>
    .plain code ([(b!"Content-Type", mime), (b!"Content-Length", decDigits size),
        (b!"ETag", fileTag (sameSecond mtime now) size mtime)] ++ ex)
      (if head then none else some (0, size))
  | none =>
    let gz := gzipApplies eff req mime size
    let tag := fileTag (gz || sameSecond mtime now) size mtime
    let vary := fileVary gz (eff.gzipVary.getD false)
    let vary206 := fileVary (gzipApplies eff (withoutRange req) mime size) (eff.gzipVary.getD false)
    let fr := fileResponse req mime size mtime now tag
    if fr.status == 200 && gz then
      .gzip (eff.gzipLevel.getD 1)
        (fun z => gzipHeaders mime (httpDate (lastModified mtime now)) tag z (eff.gzipVary.getD false) ++
          addFor adds 200) !head
    else if fr.status == 412 then .page 412 []
    else if fr.status == 416 then .page 416 [(b!"Content-Range", b!"bytes */" ++ decDigits size)]
    else if !fr.parts.isEmpty then
      .multipart mime size (fr.headers ++ vary206 ++ addFor adds fr.status) fr.parts !head
    else plainPlan fr vary vary206 adds head

/-! ## Preconditions on in-memory answers -/

/-- Methods that do not select or modify a representation (RFC 9110 §13.2.1: "such as CONNECT,
OPTIONS, or TRACE"): their conditional fields are ignored. -/
def noSelection (m : Bytes) : Bool := m == b!"CONNECT" || m == b!"OPTIONS" || m == b!"TRACE"

/-- The outcome of the preconditions of an in-memory answer (no validators): `proceed` for a
method that selects no representation (`noSelection`), else `preconditions`. -/
def condOutcome (req : Request) : Cond :=
  if noSelection req.method then .proceed else preconditions req.method req.headers none none

/-- RFC 9110 §13 for a `return` text or a directory listing answered 200. They have no entity tag
and no modification date, so `If-Unmodified-Since` and `If-Modified-Since` are ignored, a listed
`If-Match` tag never matches (412), `If-Match: *` holds, and `If-None-Match: *` gives 304 (412 for
other methods than GET and HEAD); for CONNECT, OPTIONS and TRACE they are all ignored
(`condOutcome`; nginx evaluates them). Every other answer is left alone. A 304 keeps the 200's
extra headers (`add_header`), without content. -/
def condFinal (h : HttpConf) (req : Request) : Final → Final
  | .simple 200 ct body ex =>
    match condOutcome req with
    | .proceed => .simple 200 ct body ex
    | .notModified => .simple 304 ct [] ex
    | .failed => errorFinal h 412 []
  | .listing dir uri 200 ex =>
    match condOutcome req with
    | .proceed => .listing dir uri 200 ex
    | .notModified => .simple 304 b!"text/html" [] ex
    | .failed => errorFinal h 412 []
  | f => f

/-! ## HTTPS: the certificate's server and the `Host`'s server (RFC 9110 §7.4) -/

/-- The server whose certificate a TLS handshake sends: the one the SNI name `sni` (lower-cased)
selects, or without SNI the port's default server, as `Main.pickIdentity` does. -/
def certServer (servers : List Server) (port : Nat) (sni : Option Bytes) : Option Server :=
  match sni with
  | some s => selectServer servers port (some (lowerB s))
  | none => defaultServer servers port

/-- Is the request misdirected (RFC 9110 §7.4, §15.5.20)? On a TLS connection, when the server
whose certificate was sent (`certServer`) is not the server the request's host selects; without
TLS, when the target is written `https://…`. A request without a host (HTTP/1.0 without `Host`)
is never misdirected. -/
def misdirected (servers : List Server) (port : Nat) (tls : Bool) (sni : Option Bytes)
    (req : Request) : Bool :=
  if tls then
    match req.host with
    | some host =>
      ((certServer servers port sni).map (·.idx)) != ((selectServer servers port (some host)).map (·.idx))
    | none => false
  else isPrefixB b!"https://" (lowerB req.target)

/-- Apply `f` to the final answer of a stat program. -/
def SStep.mapFinal (f : Final → Final) : SStep → SStep
  | .done x => .done (f x)
  | .stat p k => .stat p fun r => (k r).mapFinal f

/-- The answer to a request on a connection (`tls`: over TLS, `sni`: the name the handshake asked
for): 421 Misdirected Request when `misdirected`, otherwise `serveRequest`, with the preconditions
of in-memory answers (`condFinal`; files evaluate theirs in `filePlan`). Plain HTTP passes
`tls = false` and `sni = none`. -/
def answerRequest (h : HttpConf) (port : Nat) (tls : Bool) (sni : Option Bytes) (req : Request)
    (vars : Server → Vars) (users : Bytes → List (Bytes × Bytes)) : SStep :=
  if misdirected h.servers port tls sni req then .done (errorFinal h 421 [])
  else (serveRequest h port req vars users).mapFinal (condFinal h req)

/-! ## What the shell hands in

Each value the shell obtains from outside (the socket, the configuration files) goes through one
of these functions, so the specs reach what runs (`SpecConn.lean`). -/

/-- The client address `allow`/`deny` see: the TCP peer's address as the socket reports it
(`getPeerName`), most significant byte first. It is computed from the socket alone, never from a
request field (`X-Forwarded-For`, `X-Real-IP`, …). -/
def clientOf : Std.Net.SocketAddress → ClientAddr
  | .v4 a => .v4 (digitsVal 256 (a.addr.octets.toList.map (·.toNat)))
  | .v6 a => .v6 (digitsVal 65536 (a.addr.segments.toList.map (·.toNat)))

/-- The request's variables for server `sv`, as the shell passes them to `answerRequest`:
`$server_name` is `sv`'s primary name (from the configuration), `$request_uri` the request's
`originTarget`, `$remote_addr` the peer's text and `client` the peer's address (`clientOf`), both
from the socket; `$http_NAME` and `$cookie_NAME` read the request's fields; `$uri`, `$args` (and
so `$arg_NAME`) and the method are set per hop (`ServeCtx.vars`). -/
def requestVars (port : Nat) (peer : Bytes) (client : ClientAddr) (scheme : Bytes) (req : Request)
    (sv : Server) : Vars :=
  { uri := [], requestUri := req.originTarget, args := [], host := hostFor req sv,
    method := req.method, remoteAddr := peer, serverPort := decDigits port, scheme,
    serverName := sv.primaryName, client, headers := req.headers }

/-- The request's variables with the limiter's decisions so far (`handle` runs the request
again after each `Final.limit`). -/
def withGates (g : Gates) (vars : Server → Vars) : Server → Vars := fun sv => { vars sv with gates := g }

/-- The `auth_basic_user_file` table: each file the shell could read, keyed by its path as written
in the configuration, with its entries in file order (`parseUsers` of its bytes). -/
def userTable (files : List (Bytes × Bytes)) : List (Bytes × List (Bytes × Bytes)) :=
  files.map fun f => (f.1, parseUsers f.2)

/-- The users of the file at path `p`: its entries, or none at all (nobody gets in) when the file
could not be read. -/
def usersFor (table : List (Bytes × List (Bytes × Bytes))) (p : Bytes) : List (Bytes × Bytes) :=
  (table.lookup p).getD []

/-- The TLS identity (certificate and key) a handshake on `port` uses, given each server's own
(`ident`, `none` for a server without `ssl_certificate`): the identity of `certServer` (the
SNI name's server, or the port's default without SNI) when it has one; otherwise the first server
on the port that has one. -/
def pickIdentityBy {α : Type} (ident : Server → Option α) (servers : List Server) (port : Nat)
    (sni : Option Bytes) : Option α :=
  match (certServer servers port sni).bind ident with
  | some i => some i
  | none => (serversOn servers port).findSome? ident

/-- The TLS identity a handshake uses on a connection accepted on local address `la` and `port`
(`Main.pickIdentity`), given each server's own by its index (`ident sv.idx`, `none` for a server
without `ssl_certificate`): `pickIdentityBy` among the servers of that address only
(`localServers`), as nginx takes the servers of the connection's `addr:port` before it looks at
the SNI name or the default server. A server whose `listen`s on `port` all name other addresses is
never a candidate, so its certificate is never sent on this connection. -/
def pickIdentityAt {α : Type} (ident : Nat → Option α) (servers : List Server) (la : ClientAddr)
    (port : Nat) (sni : Option Bytes) : Option α :=
  pickIdentityBy (fun sv => ident sv.idx) (localServers servers la port) port sni

/-- The interim response sent before reading a body the client is waiting to send
(`Expect: 100-continue`, RFC 9110 §10.1.1): a status line and an empty line. -/
def continueWire : Bytes := renderHead 100 []

/-- nginx's answer to plain HTTP on a TLS port (status 400). -/
def plainOnTlsPage (tokens : Bool) : Bytes :=
  b!"<html>\r\n<head><title>400 The plain HTTP request was sent to HTTPS port</title></head>\r\n<body>\r\n<center><h1>400 Bad Request</h1></center>\r\n<center>The plain HTTP request was sent to HTTPS port</center>\r\n<hr><center>" ++
    serverName tokens ++ b!"</center>\r\n</body>\r\n</html>\r\n"

/-- The answer to plain HTTP on a TLS port: a 400 page, then close. -/
def plainOnTlsFinal (h : HttpConf) : Final := .simple 400 b!"text/html" (plainOnTlsPage h.serverTokens) []

/-! ## Logs -/

/-- A byte as it may appear in a log line: printable ASCII except `"` and `\`, else `\xHH`. -/
def logEscapeByte (c : UInt8) : Bytes :=
  if c == 34 || c == 92 || c < 32 || c ≥ 127 then [92, 120, hexUpper (c.toNat / 16), hexUpper (c.toNat % 16)]
  else [c]

/-- Escape request bytes for a log line (nginx's `escape=default`): the result is printable ASCII
without `"`, so a client cannot end a field or start a new line. -/
def logEscape (b : Bytes) : Bytes := b.flatMap logEscapeByte

/-- One access-log line in nginx's `combined`-like format; every request-controlled field is
escaped. -/
def accessLine (peer time reqLine : Bytes) (status sent : Nat) (referer ua : Option Bytes) : Bytes :=
  let opt (v : Option Bytes) : Bytes := match v with | some x => logEscape x | none => b!"-"
  logEscape peer ++ b!" - - [" ++ logEscape time ++ b!"] \"" ++ logEscape reqLine ++ b!"\" " ++
    decDigits status ++ [32] ++ decDigits sent ++ b!" \"" ++ opt referer ++ b!"\" \"" ++ opt ua ++
    b!"\"" ++ [10]

/-- The error-log message for an internal redirection cycle. -/
def cycleLogLine (uri : Bytes) : Bytes :=
  b!"rewrite or internal redirection cycle while processing \"" ++ logEscape uri ++ b!"\""

end LeanNginx
