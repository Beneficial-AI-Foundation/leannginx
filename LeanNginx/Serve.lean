import LeanNginx.Auth
import LeanNginx.Response
import LeanNginx.Chunked
/-!
# Serving a request (pure)

What the IO shell (`Main.lean`) used to decide itself, as pure functions with specs in
`LeanNginx/SpecServe.lean`:

* `serveRequest`: the whole answer to one request, following internal redirects (index files,
  `try_files` fallbacks) and `error_page` hops, at most `maxHops` times. Like `route`, it is a stat
  program (`SStep`); the shell answers its `stat` questions once (`Main.runServe`) and gets a
  `Final`: what to send, never a decision left to make.
* `filePlan`, `gzipHeaders`: status, headers and byte range of a file answer.
* Redirects: the `Location` is sent as routing produced it (a relative path, or the configured
  text), never built from the request's `Host` (issue #8).
* `frame`: where a request ends in the receive buffer (head, `Content-Length` body, the next
  request; a chunked body is handed to `chunkFeed`, `LeanNginx/Chunked.lean`), and `keepAfter`/`connHeader`: whether the connection stays open, and the
  `Connection` header that says so.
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

/-- The status a verdict that ends the connection answers with (the shell then closes). -/
def Frame.rejectCode : Frame → Option Nat
  | .tooLarge => some 431
  | .bad code _ _ => some code
  | .tooBig _ => some 413
  | _ => none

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
  deriving Inhabited

/-- The action whose content a final answer hands out (a file, a listing, an upstream). -/
def Final.source : Final → Option Action
  | .file p size mtime _ _ => some (.file p size mtime)
  | .listing dir _ _ _ => some (.autoindex dir)
  | .proxy up t _ _ _ _ _ => some (.proxy up t)
  | _ => none

/-- An error answer: nginx's page for `code`. -/
def errorFinal (h : HttpConf) (code : Nat) (extra : List (Bytes × Bytes)) : Final :=
  .simple code b!"text/html" (errorPage code h.serverTokens) extra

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

/-- The variables of one hop. -/
def ServeCtx.vars (c : ServeCtx) (np : NPath) (query : Option Bytes) (method : Bytes) : Vars :=
  { c.v0 with uri := np.uri, args := query.getD [], method }

/-- The routing program of one hop: `routeAuth` on the hop's path, with the hop's method and
query and the request's own credentials. -/
def ServeCtx.hop (c : ServeCtx) (np : NPath) (query : Option Bytes) (method : Bytes) : Step :=
  routeAuth c.h c.sv { c.req with method, query } (c.vars np query method) np c.users c.authz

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
    .final (.simple code ((c.eff np).defaultType.getD b!"text/plain") t
      (allowFor code ++ addFor ((c.eff np).addHeaders.getD []) code))
  | .close => .final .close
  | .proxy up t => .final (.proxy up t method err.isNone ((c.eff np).addHeaders.getD [])
      ((c.eff np).proxyHeaders.getD []) (c.vars np query method))

/-- Follow internal redirects for at most `fuel` hops; then `.cycle`. -/
def serveLoop (c : ServeCtx) : Nat → NPath → Option Bytes → Bytes → Option (Nat × List (Bytes × Bytes)) → SStep
  | 0, np, _, _, _ => .done (.cycle np.uri)
  | fuel + 1, np, query, method, err =>
    (c.hop np query method).andThen fun a =>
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

/-- `Content-Type`, `Last-Modified`, weak `ETag`, `Content-Encoding: gzip` and `Content-Length`
of the compressed bytes, and `Vary: Accept-Encoding` with `gzip_vary on`. -/
def gzipHeaders (mime : Bytes) (size : Nat) (mtime : Int) (zsize : Nat) (vary : Bool) :
    List (Bytes × Bytes) :=
  [(b!"Content-Type", mime), (b!"Last-Modified", httpDate mtime),
   (b!"ETag", weakEtag (etag size mtime)), (b!"Content-Encoding", b!"gzip"),
   (b!"Content-Length", decDigits zsize)] ++
  (if vary then [(b!"Vary", b!"Accept-Encoding")] else [])

/-- How to answer with a file. -/
inductive FilePlan where
  /-- Compress the whole file at `level`; the headers are `headers zsize` for `zsize`
  compressed bytes; status 200; the compressed bytes follow when `sendBody` (not HEAD). -/
  | gzip (level : Nat) (headers : Nat → List (Bytes × Bytes)) (sendBody : Bool)
  /-- Status, headers, and the `(offset, length)` of the file to send (`none`: no body). -/
  | plain (status : Nat) (headers : List (Bytes × Bytes)) (body : Option (Nat × Nat))

/-- The answer for a file: an `error_page` file gets the error's status and extra headers; a
normal one gets `fileResponse` (conditional requests, ranges), gzip when `gzipApplies`, and
`add_header`. HEAD gets no body. -/
def filePlan (types : List (Bytes × Bytes)) (req : Request) (path : Bytes) (size : Nat) (mtime : Int)
    (eff : Settings) (err : Option (Nat × List (Bytes × Bytes))) : FilePlan :=
  let mime := mimeFor types (eff.defaultType.getD b!"text/plain") path
  let head := req.method == b!"HEAD"
  let adds := eff.addHeaders.getD []
  match err with
  | some (code, ex) =>
    .plain code ([(b!"Content-Type", mime), (b!"Content-Length", decDigits size)] ++ ex)
      (if head then none else some (0, size))
  | none =>
    let fr := fileResponse req mime size mtime
    if fr.status == 200 && gzipApplies eff req mime size then
      .gzip (eff.gzipLevel.getD 1)
        (fun z => gzipHeaders mime size mtime z (eff.gzipVary.getD false) ++ addFor adds 200) !head
    else .plain fr.status (fr.headers ++ addFor adds fr.status) (if head then none else fr.body)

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
