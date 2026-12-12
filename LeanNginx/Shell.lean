import LeanNginx.Serve
import LeanNginx.Proxy
import LeanNginx.ProxyManners
import LeanNginx.Multipart
/-!
# The shell's loops, generic over their effects

This is the code `lnginx` runs for every connection: the connection loop, reading request bodies,
answering a request (in-memory answers, files, listings, the reverse proxy), the relay of an
upstream body, and the access log. It is written once, for any monad `m` with exceptions, over a
record of effects (`Ops`, `Link`, `FileH`): reading and writing a connection, the clocks, `stat`,
reading a file, listing a directory, connecting to an upstream, writing a log line.

* `Main.lean` instantiates it with `Std.Async` and the real effects (`Main.ioOps`, `tcpLink`,
  `tlsLink`): that is the server. `Main` keeps only what is about the operating system itself
  (sockets and their deadlines, the file cache, TLS records, listeners, worker processes).
* `LeanNginx/ShellModel.lean` instantiates the *same* functions with a pure model
  (`ExceptT IO.Error (StateM World)`: the client's and the upstream's bytes as input streams, a
  file-system snapshot, the clocks as arbitrary readings) and `LeanNginx/SpecShell.lean` proves
  what every connection does, whatever those inputs are (R43–R46).

Every decision is a pure function with a spec (`connStep`, `chunkNext`, `answerRequest`,
`filePlan`, `proxyPlan`, `upHeadStep`, `upstreamVerdict`, `RelaySt.feed`, `keepAfter`, …); the
functions here only do the I/O those say. Loops carry a step budget (`Ctx.fuel`, `2^64` in the
server, so it is never reached; when it is, the connection is closed) so that they are ordinary
structurally recursive functions about which theorems can be proved.
-/

namespace LeanNginx.Shell
open LeanNginx

/-- The bytes of a `Bytes` value, as the sockets want them. -/
def bytesOf (b : Bytes) : ByteArray := ⟨b.toArray⟩

/-- A connection: the client's (plain TCP or TLS) or an upstream's. -/
structure Link (m : Type → Type) where
  /-- Read with a timeout in ms: `none` = timed out, `some none` = the peer closed. -/
  recv : Nat → m (Option (Option ByteArray))
  /-- Write all these bytes. -/
  send : ByteArray → m Unit
  /-- Close (TLS: send `close_notify` first). -/
  close : m Unit
  /-- `http` or `https` -/
  scheme : Bytes
  /-- The SNI name the TLS handshake asked for (`none` on plain TCP, or without SNI). -/
  sni : Option Bytes := none
  /-- Set the connection's hard read limit (monotonic ms, 0 = none). -/
  limit : Nat → m Unit

/-- An open file, read from its start. -/
structure FileH (m : Type → Type) where
  /-- The next at most `n` bytes (empty at the end of the file). -/
  read : Nat → m ByteArray

/-- The effects the shell's loops use. -/
structure Ops (m : Type → Type) where
  /-- Monotonic milliseconds. -/
  monoMs : m Nat
  /-- Seconds since the epoch (the `Date` and `Last-Modified` clock). -/
  nowSecs : m Int
  /-- The `Date` cache: the second it was formatted for and its value. -/
  dateCache : m (Int × Bytes)
  setDateCache : Int × Bytes → m Unit
  /-- What the file system has at a path (`Main.statPath`). -/
  stat : Bytes → m (Option Kind)
  /-- The entries of a directory, for a listing. -/
  listDir : Bytes → m (List Entry)
  /-- The whole file at a path that was `stat`ed with this size and mtime. -/
  readWhole : String → Nat → Int → m ByteArray
  /-- The gzip encoding of that file at a level. -/
  gzipFile : String → Nat → Int → Nat → m ByteArray
  /-- Open a file for reading from its start. -/
  openFile : String → m (FileH m)
  /-- Append a line to the access log. -/
  logLine : Bytes → m Unit
  /-- Write a line to the error log. -/
  warn : String → m Unit
  /-- Connect to an upstream (throws when that fails). -/
  connect : Upstream → m (Link m)
  /-- The number of the next `multipart/byteranges` boundary to try (`multipartAnswer`; nginx
  counts from 1), shared by the connections of a worker. -/
  boundarySeq : m Nat
  setBoundarySeq : Nat → m Unit
  /-- The worker's limiter (`limit_req`/`limit_conn`), shared by its connections: apply
  `limTrans` of the call to its state as one atomic step and return the reply. -/
  limit : LimCall → m LimReply
  /-- Wait this many milliseconds (a `limit_req` delay). -/
  sleep : Nat → m Unit

/-- What a connection's loops need to know besides the effects. -/
structure Ctx where
  /-- The configuration, restricted to the connection's local address (`Config.atLocal`). -/
  http : HttpConf
  /-- `auth_basic_user_file` contents, by path (`userTable`). -/
  users : List (Bytes × List (Bytes × Bytes)) := []
  /-- This server's `Via` pseudonym. -/
  via : Bytes := b!"lnginx"
  /-- The port the connection came in on. -/
  port : Nat
  /-- The peer's address as text (`$remote_addr`, the access log). -/
  peer : String
  /-- The peer's address (`allow`/`deny`). -/
  client : ClientAddr
  /-- Is there an access log? -/
  logging : Bool := false
  /-- The step budget of every loop (`2^64` in the server). -/
  fuel : Nat := 18446744073709551616

/-- The server's step budget: no connection lives through `2^64` reads. -/
def bigFuel : Nat := 18446744073709551616

/-- `19/Nov/2026:10:00:00 +0000` -/
def logTime (t : Int) : String :=
  let s := t.toNat
  let (y, m, d) := civil (s / 86400)
  let rem := s % 86400
  toStr (pad2 d ++ [47] ++ monthNames.getD (m - 1) [] ++ [47] ++ decDigits y ++ [58] ++
    pad2 (rem / 3600) ++ [58] ++ pad2 (rem % 3600 / 60) ++ [58] ++ pad2 (rem % 60)) ++ " +0000"

/-- What answering a request did: the status, the body bytes sent, and whether the connection
stays open. -/
structure Out where
  status : Nat
  sent : Nat
  keep : Bool

/-- How reading a chunked request body ended. -/
inductive ChunkedRead where
  /-- The decoded body and the bytes after it (where the next request starts). -/
  | ok (body rest : ByteArray)
  /-- Refused with this status (400 malformed, 413 too large); the connection is closed. -/
  | refused (code : Nat)
  /-- The client closed or timed out. -/
  | gone

/-- How reading an upstream response head ended. -/
inductive UpHead where
  | ok (head : ByteArray) (rest : ByteArray)
  | closed
  | timeout
  | tooLarge

/-- What the TLS handshake on an `ssl` port gave. -/
inductive Accepted (m : Type → Type) where
  /-- A TLS connection. -/
  | tls (c : Link m)
  /-- The client spoke plain HTTP. -/
  | plain
  /-- The handshake failed. -/
  | failed

section
variable {m : Type → Type} [Monad m] [MonadExcept IO.Error m]

def sendB (c : Link m) (b : Bytes) : m Unit := c.send (bytesOf b)

/-- Close, ignoring errors. -/
def closeConn (c : Link m) : m Unit := tryCatch c.close (fun _ => pure ())

/-! ## Reading requests -/

/-- Read from `c` while `connStep` says `readHead`; return the buffer and the first other step.
The head must be complete by `deadline` (monotonic ms). `none`: the client closed or timed out. -/
def readStep (o : Ops m) (c : Link m) (deadline maxBody : Nat) :
    Nat → ByteArray → Nat → m (Option (ByteArray × ConnStep))
  | fuel, buf, scan =>
    match connStep buf scan maxBody with
    | .readHead k =>
      match fuel with
      | 0 => pure none
      | n + 1 => do
        let now ← o.monoMs
        if now ≥ deadline then pure none
        else
          match ← c.recv (deadline - now) with
          | some (some d) => readStep o c deadline maxBody n (buf ++ d) k
          | _ => pure none
    | s => pure (some (buf, s))

/-- Read until the buffer holds `need` bytes (`ms` per read). `none`: closed or timed out. -/
def readBody (c : Link m) (need ms : Nat) : Nat → ByteArray → m (Option ByteArray)
  | fuel, buf =>
    if buf.size ≥ need then pure (some buf)
    else match fuel with
      | 0 => pure none
      | n + 1 => do
        match ← c.recv ms with
        | some (some d) => readBody c need ms n (buf ++ d)
        | _ => pure none

/-- Read a chunked request body: `chunkNext` decides everything; this loop feeds it each piece
(`clientBodyTimeoutMs` per read) and collects the decoded bytes. `100 Continue` is sent once,
before the first wait, if the client asked for it. -/
def readChunked (c : Link m) (limit : Nat) :
    Nat → Bool → ChunkSt → Nat → ByteArray → ByteArray → m ChunkedRead
  | fuel, wants100, st, total, acc, piece =>
    let r := chunkNext limit st total piece
    let acc := if r.2.isEmpty then acc else acc ++ bytesOf r.2
    match r.1 with
    | .done rest => pure (.ok acc rest)
    | .refuse code => pure (.refused code)
    | .more st' total' =>
      match fuel with
      | 0 => pure .gone
      | n + 1 => do
        if wants100 then sendB c continueWire
        match ← c.recv clientBodyTimeoutMs with
        | some (some d) => readChunked c limit n false st' total' acc d
        | _ => pure .gone

/-! ## Responses -/

/-- The `Date` value for `now`, formatted at most once a second (the cache holds the last second
and its `httpDate`). -/
def dateFor (o : Ops m) (now : Int) : m Bytes := do
  let p ← o.dateCache
  if p.1 == now then pure p.2
  else do
    o.setDateCache (now, httpDate now)
    pure (httpDate now)

/-- `Server` and `Date` for the time `now`. -/
def baseHeadersAt (o : Ops m) (cx : Ctx) (now : Int) : m (List (Bytes × Bytes)) := do
  let d ← dateFor o now
  pure (baseHeaders cx.http.serverTokens d)

/-- `Server` and `Date` for the current time. -/
def baseHeadersNow (o : Ops m) (cx : Ctx) : m (List (Bytes × Bytes)) := do
  let now ← o.nowSecs
  baseHeadersAt o cx now

/-- Send an in-memory response (`simpleWire`); `keep` is the pure `keepAfter` decision, and the
`Connection` header says the same. -/
def sendSimple (o : Ops m) (cx : Ctx) (c : Link m) (head keep : Bool) (code : Nat)
    (ctype body : Bytes) (extra : List (Bytes × Bytes)) : m Out := do
  let base ← baseHeadersNow o cx
  sendB c (simpleWire head code base ctype body (extra ++ [connHeader keep]))
  pure { status := code, sent := if head || bodyless code || code == 205 then 0 else body.length, keep }

/-- Send an in-memory `Final` (`.simple`); other answers send nothing. -/
def sendFinalSimple (o : Ops m) (cx : Ctx) (c : Link m) (head keep : Bool) : Final → m Out
  | .simple code ct b ex => sendSimple o cx c head keep code ct b ex
  | _ => pure { status := 444, sent := 0, keep := false }

/-- nginx's answer for an error `code` (`errorBody`: its page, or nothing for a status without
one), with `Connection: close`. -/
def sendErrorPage (o : Ops m) (cx : Ctx) (c : Link m) (head : Bool) (code : Nat) : m Out :=
  sendSimple o cx c head false code (errorBody code cx.http.serverTokens).1
    (errorBody code cx.http.serverTokens).2 []

/-- Read and drop the next `left` bytes of a file (Lean 4.35's file handles have no seek), at
most 1 MiB per read; stops early at the end of the file. -/
def skipFile (h : FileH m) : Nat → Nat → m Unit
  | 0, _ => pure ()
  | n + 1, left =>
    if left = 0 then pure ()
    else do
      let chunk ← h.read (min left 1048576)
      if chunk.isEmpty then pure () else skipFile h n (left - chunk.size)

/-- Send the next `left` bytes of a file, at most 256 KiB per write; returns how many of them
could not be sent because the file ended. -/
def sendPieces (c : Link m) (h : FileH m) : Nat → Nat → m Nat
  | 0, left => pure left
  | n + 1, left =>
    if left = 0 then pure 0
    else do
      let chunk ← h.read (min left 262144)
      if chunk.isEmpty then pure left
      else do
        let chunk := if chunk.size > left then chunk.extract 0 left else chunk
        c.send chunk
        sendPieces c h n (left - chunk.size)

/-- Send `len` bytes of a file starting at `off`. Returns the number of bytes sent. -/
def sendFileRange (o : Ops m) (c : Link m) (path : String) (off len : Nat) : m Nat := do
  let h ← o.openFile path
  skipFile h (off + 1) off
  let left ← sendPieces c h (len + 1) len
  pure (len - left)

/-- Read the next `left` bytes of a file into `acc`, at most 256 KiB per read; stops early at the
end of the file. -/
def readPieces (h : FileH m) : Nat → Nat → ByteArray → m ByteArray
  | 0, _, acc => pure acc
  | n + 1, left, acc =>
    if left = 0 then pure acc
    else do
      let chunk ← h.read (min left 262144)
      if chunk.isEmpty then pure acc
      else
        let chunk := if chunk.size > left then chunk.extract 0 left else chunk
        readPieces h n (left - chunk.size) (acc ++ chunk)

/-- Read `len` bytes of a file starting at `off` (fewer if the file is shorter). -/
def readFileRange (o : Ops m) (path : String) (off len : Nat) : m ByteArray := do
  let h ← o.openFile path
  skipFile h (off + 1) off
  readPieces h (len + 1) len .empty

/-- The bytes of the parts `(first, last)` of a file, each read as `readFileRange` reads it. -/
def readParts (o : Ops m) (path : String) : List (Nat × Nat) → m (List Bytes)
  | [] => pure []
  | (a, b) :: ps => do
    let d ← readFileRange o path a (b + 1 - a)
    let ds ← readParts o path ps
    pure (d.data.toList :: ds)

/-- A 206 with several parts (`FilePlan.multipart`): read the parts' bytes (`readParts`), build the
body with `multipartAnswer` (boundary numbers from the counter on), and send the head (`base`, its
`Content-Type` and `Content-Length`, the plan's fields, `Connection`) and the body in one write.
If the parts read cannot be framed (a part was read short: the file changed), `whole` instead. -/
def sendMultipart (o : Ops m) (cx : Ctx) (c : Link m) (req : Request) (pathS : String)
    (base : List (Bytes × Bytes)) (mime : Bytes) (fsize : Nat) (hs : List (Bytes × Bytes))
    (ps : List (Nat × Nat)) (sendBody : Bool) (whole : m Out) : m Out := do
  let datas ← readParts o pathS ps
  let seed ← o.boundarySeq
  match multipartAnswer seed mime fsize ps datas with
  | some (k, fs, body) => do
    o.setBoundarySeq (k + 1)
    let keep := keepAfter cx.http.keepaliveTimeout req 206 true
    sendB c (renderHead 206 (base ++ fs ++ hs ++ [connHeader keep]) ++
      (if sendBody then body else []))
    pure { status := 206, sent := if sendBody then body.length else 0, keep }
  | none => whole

/-- Send a file answer as `filePlan` says for the request `preq` (`req` itself, or `req` without its
`Range` field). One clock reading is both the `Date` and the `now` of `filePlan`, so
`Last-Modified` is never later than `Date`. A multipart answer reads its parts (`readParts`) and
builds the body with `multipartAnswer`; if a part was read short (the file changed), `whole` is
sent instead. -/
def sendFileAs (o : Ops m) (cx : Ctx) (c : Link m) (req preq : Request) (path : Bytes) (size : Nat)
    (mtime : Int) (eff : Settings) (err : Option (Nat × List (Bytes × Bytes))) (whole : m Out) :
    m Out := do
  let head := req.method == b!"HEAD"
  let ka := cx.http.keepaliveTimeout
  match toStrStrict? path with
  -- `statPath` only reports paths that are valid UTF-8, so this is never taken
  | none => sendErrorPage o cx c head 500
  | some pathS =>
    let now ← o.nowSecs
    let base ← baseHeadersAt o cx now
    match filePlan cx.http.types preq path size mtime now eff err with
    | .gzip level hdrs sendBody => do
      let z ← o.gzipFile pathS size mtime level
      let keep := keepAfter ka req 200 true
      sendB c (renderHead 200 (base ++ hdrs z.size ++ [connHeader keep]))
      if sendBody then c.send z
      pure { status := 200, sent := if sendBody then z.size else 0, keep }
    | .page code ex =>
      sendSimple o cx c head (keepAfter ka req code true) code
        (errorBody code cx.http.serverTokens).1 (errorBody code cx.http.serverTokens).2 ex
    | .multipart mime fsize hs ps sendBody =>
      sendMultipart o cx c req pathS base mime fsize hs ps sendBody whole
    | .plain st hs body =>
      let keep := keepAfter ka req st true
      let hdr := renderHead st (base ++ hs ++ [connHeader keep])
      match body with
      | none => do
        sendB c hdr
        pure { status := st, sent := 0, keep }
      | some (off, len) =>
        let ranged : m Out := do
          sendB c hdr
          let n ← sendFileRange o c pathS off len
          pure { status := st, sent := n, keep := keepAfter ka req st (n == len) }
        -- small whole files: header and body in one write (one event-loop operation)
        if off == 0 && len == size && size ≤ 65536 then do
          let data ← o.readWhole pathS size mtime
          if data.size == size then do
            c.send (bytesOf hdr ++ data)
            pure { status := st, sent := size, keep }
          else ranged
        else ranged

/-- The request without its `Range` field. -/
def noRange (req : Request) : Request :=
  { req with headers := req.headers.filter (·.1 != b!"range") }

/-- Send a file answer (`sendFileAs`). If a multipart answer's file changed while its parts were
read, the whole file is answered (the request without `Range`); if that changes again, 500. -/
def sendFile (o : Ops m) (cx : Ctx) (c : Link m) (req : Request) (path : Bytes) (size : Nat)
    (mtime : Int) (eff : Settings) (err : Option (Nat × List (Bytes × Bytes))) : m Out :=
  sendFileAs o cx c req req path size mtime eff err
    (sendFileAs o cx c req (noRange req) path size mtime eff err
      (sendErrorPage o cx c (req.method == b!"HEAD") 500))

/-! ## Reverse proxy -/

/-- Read an upstream response head: `upHeadStep` says whether the bytes so far hold one. -/
def readUpHead (o : Ops m) (c : Link m) (deadline : Nat) : Nat → ByteArray → Nat → m UpHead
  | fuel, buf, scan =>
    match upHeadStep buf scan with
    | .head h rest => pure (.ok h rest)
    | .tooLarge => pure .tooLarge
    | .more k =>
      match fuel with
      | 0 => pure .timeout
      | n + 1 => do
        let now ← o.monoMs
        if now ≥ deadline then pure .timeout
        else
          match ← c.recv (deadline - now) with
          | none => pure .timeout
          | some none => pure .closed
          | some (some d) => readUpHead o c deadline n (buf ++ d) k

/-- Send what `RelaySt.feed` said to send of the piece `d`; the number of bytes sent. -/
def sendRelayOut (c : Link m) (d : ByteArray) : RelayOut → m Nat
  | .prefix k =>
    let k := min k d.size
    if k > 0 then do
      c.send (if k == d.size then d else d.extract 0 k)
      pure k
    else pure k
  | .data b =>
    if b.isEmpty then pure b.length
    else do
      sendB c b
      pure b.length

/-- Send the chunk `RelaySt.feedChunked` says for the piece `d`, in one write: the size line, the
data, CRLF (`chunkWire`), then the last chunk if the body ended (`fin`). The number of data bytes
sent. -/
def sendRelayChunk (c : Link m) (d : ByteArray) (out : RelayOut) (fin : Bool) : m Nat :=
  match out with
  | .prefix k =>
    let k := min k d.size
    if k > 0 then do
      c.send (bytesOf (chunkHead k) ++ d.extract 0 k ++ bytesOf (crlf ++ (if fin then lastChunk else [])))
      pure k
    else if fin then do
      sendB c lastChunk
      pure k
    else pure k
  | .data b =>
    let w := chunkWire b ++ (if fin then lastChunk else [])
    if w.isEmpty then pure b.length
    else do
      sendB c w
      pure b.length

/-- Send what the client gets of the piece `d` in state `st`: `RelaySt.feed`'s bytes, or (re-chunked,
`chunked`) those bytes as a chunk, then the last chunk if the body ends with this piece. -/
def sendPiece (c : Link m) (chunked : Bool) (st : RelaySt) (d : ByteArray) : m Nat :=
  if chunked then sendRelayChunk c d (st.feed d).2 (st.feed d).1.complete
  else sendRelayOut c d (st.feed d).2

/-- The upstream closed while the relay was in state `st`: a re-chunked body that this completes
(`RelaySt.eofChunked`) gets its last chunk; the relay is complete as `RelaySt.close` says. -/
def relayEof (c : Link m) (chunked : Bool) (st : RelaySt) (acc : Nat) : m (Nat × Bool) :=
  if chunked && !st.eofChunked.2.isEmpty then do
    sendB c st.eofChunked.2
    pure (acc, st.close.complete)
  else pure (acc, st.close.complete)

/-- Relay an upstream body: feed `piece` to `RelaySt.feed`, send what it says (`sendPiece`: as one
chunk when the client gets the body re-chunked, `chunked`), and read the next piece
(`upstreamTimeoutMs`) while the state is `waiting`. When the upstream closes, the relay ends as
`relayEof` says (a body delimited by the close is then complete). `(sent, complete)`. -/
def relayLoop (up c : Link m) (chunked : Bool) : Nat → RelaySt → ByteArray → Nat → m (Nat × Bool)
  | fuel, st, piece, acc =>
    if !st.waiting then pure (acc, st.complete)
    else do
      let n ← sendPiece c chunked st piece
      if !(st.feed piece).1.waiting then pure (acc + n, (st.feed piece).1.complete)
      else match fuel with
        | 0 => pure (acc + n, false)
        | k + 1 => do
          match ← up.recv upstreamTimeoutMs with
          | some (some d) => relayLoop up c chunked k (st.feed piece).1 d (acc + n)
          | some none => relayEof c chunked (st.feed piece).1 (acc + n)
          | none => pure (acc + n, false)

/-- Relay the body (`relayMode`), starting with the bytes read after the head; re-chunked for the
client when `chunked` (`chunkOut`). Errors on either side end the relay (incomplete); the caller
then closes both connections. -/
def relayBody (cx : Ctx) (up c : Link m) (mode : RelayMode) (rest : ByteArray) (chunked : Bool) :
    m (Nat × Bool) :=
  tryCatch (relayLoop up c chunked cx.fuel (RelaySt.start mode) rest 0) (fun _ => pure (0, false))

/-- The upstream's final response head: interim (1xx) heads are relayed to the client as
`interimWire` says (nothing to an HTTP/1.0 client) and skipped, any number of them (RFC 9110
§15.2: "one or more"); the deadline is for the final head, so an upstream cannot hold the client
longer than `upstreamTimeoutMs` with interim heads. The count is bounded only by the fuel. -/
def readFinal (o : Ops m) (cx : Ctx) (c us : Link m) (minor deadline : Nat) :
    Nat → ByteArray → m (Except UpFailure (Nat × List (Bytes × Bytes) × UpFrame × ByteArray))
  | 0, _ => pure (.error .bad)
  | n + 1, buf => do
    match ← readUpHead o us deadline cx.fuel buf 0 with
    | .ok h rest =>
      match upstreamVerdict h.toList with
      | .interim code ihs =>
        let w := interimWire minor code ihs
        if w.isEmpty then readFinal o cx c us minor deadline n rest
        else do
          sendB c w
          readFinal o cx c us minor deadline n rest
      | .final code hs fr => pure (.ok (code, hs, fr, rest))
      | .bad => pure (.error .bad)
    | .timeout => pure (.error .timeout)
    | .closed => pure (.error .closed)
    | .tooLarge => pure (.error .tooLarge)

/-- Send the request to a connected upstream and read its final head; an exception (either
side) counts as a broken upstream (502). -/
def askUpstream (o : Ops m) (cx : Ctx) (c us : Link m) (req : Request) (body : ByteArray)
    (up : Upstream) (target method : Bytes) (fields : List (Bytes × Bytes)) :
    m (Except UpFailure (Nat × List (Bytes × Bytes) × UpFrame × ByteArray)) :=
  tryCatch
    (do
      us.send (bytesOf (proxyHead method target fields) ++ body)
      let t ← o.monoMs
      readFinal o cx c us req.minor (t + upstreamTimeoutMs) cx.fuel .empty)
    (fun e => do
      o.warn s!"upstream {up.host}:{up.port}: {e}"
      pure (.error .bad))

/-- Proxy over a connected upstream `us`. Once the head is sent to the client, no other response
is ever written on this connection: a failure while relaying closes it. The upstream connection
is closed on every path. -/
def proxyOn (o : Ops m) (cx : Ctx) (c us : Link m) (req : Request) (body : ByteArray)
    (up : Upstream) (target method : Bytes) (fields adds : List (Bytes × Bytes)) : m Out := do
  let head := req.method == b!"HEAD"
  let ka := cx.http.keepaliveTimeout
  match ← askUpstream o cx c us req body up target method fields with
  | .error e => do
    closeConn us
    sendErrorPage o cx c head (upstreamErrorCode e)
  | .ok (code, hs, fr, rest) => do
    let chunked := chunkOut req.minor head fr
    let keep := keepAfter ka req code (fr.delimited || chunked)
    let base ← tryCatch (baseHeadersNow o cx) (fun e => do closeConn us; throw e)
    tryCatch (sendB c (renderHead code (relayFields base code hs fr adds keep chunked)))
      (fun e => do closeConn us; throw e)
    let r ← relayBody cx us c (relayMode head fr) rest chunked
    closeConn us
    pure { status := code, sent := r.1,
           keep := keepAfter ka req code ((fr.delimited || chunked) && r.2) }

/-- Proxy a request: `proxyPlan` decides (508 for a request that already went through this
server, the `OPTIONS`/`Max-Forwards: 0` answer, or the fields to forward); then one connection
attempt and one request (`proxyOn`). -/
def proxyRequest (o : Ops m) (cx : Ctx) (c : Link m) (req : Request) (body : ByteArray)
    (up : Upstream) (target method : Bytes) (adds sets : List (Bytes × Bytes)) (vars : Vars) :
    m Out := do
  let head := req.method == b!"HEAD"
  let ka := cx.http.keepaliveTimeout
  match proxyPlan cx.via req.minor method (upstreamHost up) req.headers body.size
      (proxyLookup req.headers vars up) sets with
  | .loop => do
    o.warn s!"request loop detected: Via already names this server, not forwarded to {up.host}:{up.port}"
    sendErrorPage o cx c head 508
  | .badMaxForwards => sendErrorPage o cx c head 400
  | .options => sendSimple o cx c head (keepAfter ka req 200 true) 200 b!"text/plain" [] []
  | .forward fields => do
    let us? ← tryCatch (do let l ← o.connect up; pure (some l))
      (fun e => do
        o.warn s!"connect() to {up.host}:{up.port} failed ({e}) while connecting to upstream"
        pure none)
    match us? with
    | none => sendErrorPage o cx c head 502
    | some us => proxyOn o cx c us req body up target method fields adds

/-! ## Request handling -/

/-- Write the access log line of one request (if there is an access log). -/
def accessLog (o : Ops m) (cx : Ctx) (reqLine : Bytes) (req? : Option Request) (out : Out) :
    m Unit :=
  if !cx.logging then pure ()
  else do
    let t ← o.nowSecs
    let hdr (n : Bytes) : Option Bytes := req?.bind (header? ·.headers n)
    o.logLine (accessLine (ofStr cx.peer) (ofStr (logTime t)) reqLine out.status out.sent
      (hdr b!"referer") (hdr b!"user-agent"))

/-- Answer the stat questions of a serve program. -/
def runServe (o : Ops m) : SStep → m Final
  | .done f => pure f
  | .stat p k => do
    let r ← o.stat p
    runServe o (k r)

/-- Send the answer `f` that `answerRequest` decided. -/
def sendAnswer (o : Ops m) (cx : Ctx) (c : Link m) (req : Request) (body : ByteArray) :
    Final → m Out
  | .simple code ct b ex =>
    sendSimple o cx c (req.method == b!"HEAD") (keepAfter cx.http.keepaliveTimeout req code true)
      code ct b ex
  | .listing dir uri code ex => do
    let es ← o.listDir dir
    sendSimple o cx c (req.method == b!"HEAD") (keepAfter cx.http.keepaliveTimeout req code true)
      code b!"text/html" (autoindexPage uri es) ex
  | .file path size mtime eff err => sendFile o cx c req path size mtime eff err
  | .proxy up target method fwd adds sets pv =>
    proxyRequest o cx c req (if fwd then body else .empty) up target method adds sets pv
  | .close | .cycle _ | .limit .. => pure { status := 444, sent := 0, keep := false }

/-- Send the answer `f`: an internal-redirect cycle is logged and answered 500 (`cycleFinal`); a
`limit` question still open when the shell's question budget is spent is answered 500. -/
def answerFinal (o : Ops m) (cx : Ctx) (c : Link m) (req : Request) (body : ByteArray) :
    Final → m Out
  | .cycle uri => do
    o.warn (toStr (cycleLogLine uri))
    sendAnswer o cx c req body (cycleFinal cx.http)
  | .limit .. => sendAnswer o cx c req body (errorFinal cx.http 500 [])
  | f => sendAnswer o cx c req body f

/-- Give back the `limit_conn` places `held` (`LimCall.free`); nothing to do for none. -/
def release (o : Ops m) (cx : Ctx) (held : List LimitConn) : m Unit :=
  if held.isEmpty then pure ()
  else do
    let _ ← o.limit (.free cx.client held)
    pure ()

/-- Wait `d` ms (`limit_req`'s delay), if it is not 0. -/
def pause (o : Ops m) (d : Nat) : m Unit := if d > 0 then o.sleep d else pure ()

/-- Run `x`, then give back the places `held`, whether `x` returned or threw. -/
def withRelease (o : Ops m) (cx : Ctx) (held : List LimitConn) (x : m Out) : m Out := do
  let out ← tryCatch x (fun e => do
    release o cx held
    throw e)
  release o cx held
  pure out

/-- The request's answer with `limit_req`/`limit_conn` applied: run `answerRequest` with the gates
decided so far (`withGates`); on `Final.limit`, ask the limiter (`LimCall.ask` with a clock
reading; `limTrans` decides), wait the delay it decided, run again with its gates (`Gates.after`),
and give back the `limit_conn` places it took when that is finished, however it ends
(`withRelease`). Each question decides at least one gate (`limitDecide_progress`), so two
questions suffice; the budget is three, and a question after that is answered 500. -/
def gated (o : Ops m) (cx : Ctx) (c : Link m) (req : Request) (body : ByteArray) :
    Nat → Gates → m Out
  | 0, g => do
    let f ← runServe o
      (answerRequest cx.http cx.port (c.scheme == b!"https") c.sni req
        (withGates g (requestVars cx.port (ofStr cx.peer) cx.client c.scheme req)) (usersFor cx.users))
    answerFinal o cx c req body f
  | n + 1, g => do
    let f ← runServe o
      (answerRequest cx.http cx.port (c.scheme == b!"https") c.sni req
        (withGates g (requestVars cx.port (ofStr cx.peer) cx.client c.scheme req)) (usersFor cx.users))
    match f with
    | .limit ask hop => do
      let now ← o.monoMs
      let r ← o.limit (.ask cx.client now ask g.req g.conn)
      withRelease o cx r.took (do
        pause o r.delay
        gated o cx c req body n (g.after hop r.rg r.cg))
    | f => answerFinal o cx c req body f

/-- Serve one parsed request: `answerRequest` decides (421 for a misdirected request, internal
redirects, `error_page`, at most `maxHops` hops, preconditions, `limit_req`/`limit_conn` through
`gated`), this function only moves the bytes. -/
def handle (o : Ops m) (cx : Ctx) (c : Link m) (req : Request) (body : ByteArray) : m Out :=
  gated o cx c req body 3 {}

/-- After a request's head (and a `Content-Length` body) is read: the step to act on. A pending
body gets `100 Continue` first if the client asked for it (RFC 9110 §10.1.1), then it is read and
the buffer stepped again. -/
def bodyStep (c : Link m) (maxBody fuel : Nat) (buf : ByteArray) : ConnStep → m ConnStep
  | .readBody req need => do
    if req.wants100Continue then sendB c continueWire
    match ← readBody c need clientBodyTimeoutMs fuel buf with
    | some all => pure (connStep all 0 maxBody)
    | none => pure (.readBody req need)
  | s => pure s

/-- The connection loop: I/O around `connStep`, which makes every decision. It reads while the
step says `readHead` (until `headTimeoutMs`) or `readBody`, answers `serve` and continues with
exactly the step's `rest` when the answer keeps the connection open (`keepAfter`), reads a chunked
body with `chunkNext` (which gives the rest), and sends `refuse` and closes. -/
def connLoop (o : Ops m) (cx : Ctx) (c : Link m) : Nat → ByteArray → Bool → m Unit
  | 0, _, _ => closeConn c
  | n + 1, buf, first => do
    let t ← o.monoMs
    let deadline := t + headTimeoutMs cx.http first
    let maxBody := bodyLimit cx.http
    c.limit deadline
    let res ← readStep o c deadline maxBody cx.fuel buf 0
    c.limit 0
    match res with
    | none => closeConn c
    | some (buf, s) => do
      let s ← bodyStep c maxBody cx.fuel buf s
      match s with
      | .serve req line body rest => do
        let out ← handle o cx c req body
        accessLog o cx line (some req) out
        if out.keep then connLoop o cx c n rest false else closeConn c
      | .chunked req line piece => do
        match ← readChunked c maxBody cx.fuel req.wants100Continue .start 0 .empty piece with
        | .ok body rest => do
          let out ← handle o cx c req body
          accessLog o cx line (some req) out
          if out.keep then connLoop o cx c n rest false else closeConn c
        | .refused code => do
          let out ← sendErrorPage o cx c (req.method == b!"HEAD") code
          accessLog o cx line (some req) out
          closeConn c
        | .gone => closeConn c
      | .refuse code headOnly req line => do
        let out ← sendErrorPage o cx c headOnly code
        accessLog o cx line req out
        closeConn c
      | .readHead _ => closeConn c
      | .readBody .. => closeConn c

/-- One accepted connection on a port (`ssl`: a TLS port). A plain connection runs the loop; on
a TLS port the handshake (`accept`) gives the TLS connection the loop runs on, a plain-HTTP
client gets nginx's 400 page, and a failed handshake is closed. Whatever goes wrong, the
connection is closed (a TLS one with `close_notify`). -/
def serveConn (o : Ops m) (cx : Ctx) (ssl : Bool) (plain : Link m) (accept : m (Accepted m)) :
    m Unit :=
  if !ssl then
    tryCatch (connLoop o cx plain cx.fuel .empty true) (fun _ => closeConn plain)
  else
    tryCatch
      (do
        match ← accept with
        | .tls t => tryCatch (connLoop o cx t cx.fuel .empty true) (fun _ => closeConn t)
        | .plain => do
          let out ← sendFinalSimple o cx plain false false (plainOnTlsFinal cx.http)
          accessLog o cx [] none out
          closeConn plain
        | .failed => closeConn plain)
      (fun _ => closeConn plain)

end

end LeanNginx.Shell
