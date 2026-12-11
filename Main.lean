import LeanNginx.Proxy
import LeanNginx.ProxyManners
import LeanNginx.Serve
import LeanNginx.Multipart
import LeanTLS.Server
import Zip.Native.Gzip
import Std.Async
import Std.Data.HashMap
/-!
# lnginx — the IO shell

Everything that touches sockets, files and clocks lives here; every decision is made by the
pure, specified code in `LeanNginx/`: the connection loop (`connStep`: read more, answer, where
the next request starts, refuse and close; `chunkNext` for chunked request bodies; `keepAfter`),
request parsing (`parseRequest`), the values taken from outside (`clientOf` for the peer,
`requestVars`, `usersFor` over `userTable`, `pickIdentityBy`), the whole answer with
internal redirects and `error_page` (`answerRequest`: 421, then `serveRequest` over
`route`/`routeAuth`, then `condFinal`), file answers (`filePlan`, `gzipHeaders`), the proxy's request and
response heads and body framing (`proxyPlan`, `proxyHead`, `upHeadStep`, `upstreamVerdict`,
`interimWire`, `clientFields`, `relayMode`, `RelaySt.feed`), responses (`renderHead`, `simpleWire`, `errorPage`, `autoindexPage`) and
log lines (`accessLine`, `cycleLogLine`), timeouts (`headTimeoutMs`, `clientBodyTimeoutMs`,
`sendTimeoutMs`, `upstreamTimeoutMs`). This file only moves bytes; it is not covered by specs
(`LeanNginx/SpecConn.lean` says what the functions it calls guarantee).

Networking uses Lean's built-in `Std.Async` (libuv); TLS 1.3 comes from LeanTLS
(`LeanTLS.Server`). The only hand-written C is `c/reuseport.c` (a small SO_REUSEPORT and
socket-abort shim); everything else is Lean or compiler-generated.
-/
open Std.Async Std.Net LeanNginx

def version : String := "0.1.0"

/-! ## Small helpers -/

def bytesOf (b : Bytes) : ByteArray := ⟨b.toArray⟩

def nowSecs : IO Int := return (← Std.Time.Timestamp.now).toSecondsSinceUnixEpoch.val

def eprintln (s : String) : IO Unit := IO.eprintln s!"lnginx: {s}"

def isAbs (b : Bytes) : Bool := b.head? == some 47

def resolveIn (dir : Bytes) (p : Bytes) : Bytes := if isAbs p then p else dir ++ [47] ++ p

def addrString : SocketAddress → String
  | .v4 a => (IPAddr.v4 a.addr).toString
  | .v6 a => (IPAddr.v6 a.addr).toString

/-! ## Configuration loading -/

/-- `*` in the last path component (`conf.d/*.conf`). -/
def globMatch (pat name : String) : Bool :=
  match pat.splitOn "*" with
  | [p] => p == name
  | [a, b] => name.startsWith a && name.endsWith b && name.length ≥ a.length + b.length
  | _ => false

def globFiles (path : String) : IO (List String) := do
  let fp : System.FilePath := path
  match fp.fileName with
  | some fn =>
    if fn.contains '*' then
      let dir := fp.parent.getD "."
      let entries ← dir.readDir
      let names := entries.toList.map (·.fileName) |>.filter (globMatch fn) |>.mergeSort (· ≤ ·)
      return names.map fun (n : String) => (dir / n).toString
    else return [path]
  | none => return [path]

partial def expandIncludes (confDir : Bytes) (depth : Nat) : List Directive → IO (List Directive)
  | [] => pure []
  | d :: ds => do
    let rest ← expandIncludes confDir depth ds
    if d.name == b!"include" then
      if depth > 10 then throw (IO.userError "include nesting too deep")
      let [pat] := d.args | throw (IO.userError "invalid number of arguments in \"include\" directive")
      let files ← globFiles (toStr (resolveIn confDir pat))
      let mut out := []
      for f in files do
        let txt ← try IO.FS.readBinFile f catch e =>
          throw (IO.userError s!"open() \"{f}\" failed ({e})")
        match parseDirectives txt.toList with
        | .ok sub => out := out ++ (← expandIncludes confDir (depth + 1) sub)
        | .error e => throw (IO.userError s!"{e} in {f}")
      pure (out ++ rest)
    else match d.block with
      | some b => pure (.mk d.name d.args (some (← expandIncludes confDir depth b)) :: rest)
      | none => pure (d :: rest)

def absSettings (pfx : Bytes) (s : Settings) : Settings :=
  { s with root := (resolveIn pfx ·) <$> s.root }

/-- Relative `root`/`alias` paths are relative to the prefix, as in nginx. -/
def absolutize (pfx : Bytes) (c : Config) : Config :=
  let http := c.http
  let hs := absSettings pfx { http.s with root := http.s.root <|> some defaultRoot }
  let servers := http.servers.map fun sv =>
    { sv with s := absSettings pfx sv.s,
              locations := sv.locations.map fun l =>
                { l with s := absSettings pfx l.s, alias := (resolveIn pfx ·) <$> l.alias } }
  { c with http := { http with s := hs, servers } }

def loadConfig (pfx confFile : String) : IO (Config × List String) := do
  let txt ← try IO.FS.readBinFile confFile catch e =>
    throw (IO.userError s!"open() \"{confFile}\" failed ({e})")
  let ds ← match parseDirectives txt.toList with
    | .ok ds => pure ds
    | .error e => throw (IO.userError s!"{e} in {confFile}")
  let confDir := ((confFile : System.FilePath).parent.getD ".").toString
  let ds ← expandIncludes (ofStr confDir) 0 ds
  match elabConfig ds with
  | .ok (cfg, warns) => pure (absolutize (ofStr pfx) cfg, warns)
  | .error e => throw (IO.userError s!"{e} in {confFile}")

/-! ## Environment -/

/-- A socket whose reads have a deadline, enforced by the watchdog (`sweeper`). -/
structure Watch where
  sock : TCP.Socket.Client
  /-- Monotonic milliseconds by which the pending read must finish; 0 = no read pending. -/
  deadline : IO.Ref Nat
  /-- Monotonic milliseconds by which the pending write must finish (nginx's `send_timeout`,
  60 s per write); 0 = no write pending. -/
  sendDeadline : IO.Ref Nat
  /-- A hard limit for every read until it is reset (0 = none): the end of the TLS handshake or of
  the request head, however many reads they take (LeanTLS reads a record in several). -/
  limit : IO.Ref Nat

abbrev Registry := Std.Mutex (Std.HashMap Nat Watch)

/-- A cached small file: its bytes and, once asked for, its gzip encoding at one level. -/
structure CachedFile where
  size : Nat
  mtime : Int
  data : ByteArray
  gz : Option (Nat × ByteArray) := none

/-- Small-file cache (like nginx's `open_file_cache`, plus compressed copies). -/
structure FileCache where
  files : Std.HashMap String CachedFile := {}
  bytes : Nat := 0

structure Env where
  cfg : Config
  log : Option (Std.Mutex IO.FS.Handle)
  /-- TLS identity of each server (by `Server.idx`), for servers with `listen … ssl`. -/
  idents : Array (Option LeanTLS.Server.Identity) := #[]
  /-- Every open socket with its read deadline. -/
  watches : Registry
  /-- Open client connections (at most `worker_connections`). -/
  active : IO.Ref Nat
  nextId : IO.Ref Nat
  /-- `(second, "Date" value)`, so the date is formatted once a second, not per response. -/
  dateCache : IO.Ref (Int × Bytes)
  fileCache : Std.Mutex FileCache
  /-- `auth_basic_user_file` contents, keyed by the path as written in the configuration. -/
  users : List (Bytes × List (Bytes × Bytes)) := []
  /-- The `root`/`alias` directories that live on a case-insensitive file system (macOS, Windows,
  casefolded Linux mounts); see `statPath`. -/
  caseless : List Bytes := []
  /-- This server's `Via` pseudonym (random per start, shared by its worker processes). -/
  via : Bytes := b!"lnginx"
  /-- The number of the next multipart boundary to try (`multipartAnswer`; nginx counts from 1). -/
  boundarySeq : IO.Ref Nat
  /-- The `limit_req`/`limit_conn` zones and the latest clock reading the limiter used (its clock
  never goes back, so its calls are in time order, as `limRun_req_bound` assumes). Changed only by
  `limitDecide` and `connFree`, under the mutex. -/
  limiter : Std.Mutex (Limiter × Nat)

def Env.http (e : Env) : HttpConf := e.cfg.http

/-! ## File system -/

/-- On a case-insensitive file system, `stat` finds `/srv/www/Admin/x` for the path
`/srv/www/admin/x` (and on macOS also other Unicode spellings of a name). The routing specs model
the file system as a function of the path bytes, and locations are matched on those bytes, so
`GET /ADMIN/x` would select `location /` but read the file under `location /admin/`, past its
`auth_basic`. Below a directory listed in `caseless`, a path therefore only counts as existing
when every component below it is spelled exactly as on disk, as on a case-sensitive system. -/
def exactNames (dir : System.FilePath) : List String → IO Bool
  | [] => pure true
  | c :: rest => do
    let es ← try dir.readDir catch _ => pure #[]
    if es.any (·.fileName == c) then exactNames (dir / c) rest else pure false

def statPath (caseless : List Bytes) (p : Bytes) : IO (Option Kind) := do
  match toStrStrict? p with
  | none => pure none
  | some s =>
    try
      let m ← System.FilePath.metadata s
      let exact ← match caseless.filter (fun b => isPrefixB (b ++ [47]) p) with
        | [] => pure true
        | bs =>
          let b := (bs.foldl (fun x y => if x.length < y.length then y else x) [])
          let rest := (splitOnByte 47 (p.drop (b.length + 1))).filter (!·.isEmpty)
          match toStrStrict? b, rest.mapM toStrStrict? with
          | some bS, some cs => exactNames bS cs
          | _, _ => pure false
      if !exact then pure none
      else match m.type with
        | .dir => pure (some .dir)
        | .file => pure (some (.file m.byteSize.toNat m.modified.sec))
        | _ => pure none
    catch _ => pure none

/-- Interpret a stat program with real `stat` calls. -/
def runStep (caseless : List Bytes) : Step → IO Action
  | .done a => pure a
  | .stat p k => do
    let r ← statPath caseless p
    runStep caseless (k r)

/-- Is `dir` on a case-insensitive file system? (The same directory is found with the case of
every letter flipped.) -/
def caselessDir (dir : Bytes) : IO Bool := do
  let flip (c : UInt8) : UInt8 := if isUpper c then c + 32 else if isLowerA c then c - 32 else c
  let f := dir.map flip
  if f == dir then return false
  match toStrStrict? dir, toStrStrict? f with
  | some d, some fs =>
    try
      let a ← System.FilePath.metadata d
      let b ← System.FilePath.metadata fs
      return a.type == .dir && b.type == .dir && a.byteSize == b.byteSize && a.modified == b.modified
    catch _ => return false
  | _, _ => return false

def listDir (p : Bytes) : IO (List Entry) := do
  let some s := toStrStrict? p | return []
  let es ← (s : System.FilePath).readDir
  let mut out := []
  for e in es do
    try
      let m ← e.path.metadata
      out := { name := ofStr e.fileName, isDir := m.type == .dir, size := m.byteSize.toNat,
               mtime := m.modified.sec } :: out
    catch _ => pure ()
  return out

/-! ## Sockets -/

/-- Receive with a timeout: `none` = timed out, `some none` = peer closed.

A read only records its deadline; one watchdog task per server (`sweeper`) checks all deadlines
once a second and cancels overdue reads (`cancelRecv` resolves the read's promise to `none`).
This costs one libuv operation per read instead of four (a timer per read, or `Selectable.one`,
which on Lean 4.35 costs ~4x throughput). Timeouts are therefore accurate to about a second, as
in nginx. After a timeout the caller closes the connection. -/
def recvW (w : Watch) (ms : Nat) : Async (Option (Option ByteArray)) := do
  let now ← IO.monoMsNow
  let lim ← w.limit.get
  if lim != 0 && now ≥ lim then return none
  w.deadline.set (if lim != 0 && lim < now + ms then lim else now + ms)
  let p ← w.sock.native.recv? 65536
  let r ← MonadAwait.await p.result?
  w.deadline.set 0
  match r with
  | none => return none
  | some (.ok v) => return some v
  | some (.error e) => throw e

/-- Make the kernel fail a pending write on this socket (see `c/reuseport.c`). -/
@[extern "lnginx_tcp_abort"]
opaque abortSocket (socket : @& Std.Internal.UV.TCP.Socket) : IO Unit

/-- Send with nginx's `send_timeout`: a write that makes no progress for 60 s (a client that does
not read) is failed by the watchdog, which closes the connection.

The deadline is per write call, not per progress as in nginx: a call must finish within 60 s.
Calls are bounded (file bodies go out in 256 KiB pieces, `sendFileRange`; in-memory bodies are
at most a 64 KiB file plus head, a listing or error page, or a gzip encoding of at most
`gzipMaxSize` input), so only a client reading slower than about 4 KiB/s for a whole call is cut
off, where nginx would wait as long as some bytes move every 60 s. -/
def sendW (w : Watch) (d : ByteArray) : Async Unit := do
  w.sendDeadline.set ((← IO.monoMsNow) + sendTimeoutMs)
  try w.sock.send d finally w.sendDeadline.set 0

/-- The watchdog: once a second, cancel every read that is past its deadline and abort every
write that is. -/
partial def sweeper (reg : Registry) : Async Unit := do
  Std.Async.sleep 1000
  let now ← IO.monoMsNow
  let ws ← reg.atomically do return (← get).toArray
  for (_, w) in ws do
    let d ← w.deadline.get
    if d != 0 && now ≥ d then w.sock.native.cancelRecv
    let sd ← w.sendDeadline.get
    if sd != 0 && now ≥ sd then
      w.sendDeadline.set 0
      try abortSocket w.sock.native catch _ => pure ()
  sweeper reg

/-- Register a socket with the watchdog for the duration of `k`. -/
def withWatch (env : Env) (c : TCP.Socket.Client) (k : Watch → Async α) : Async α := do
  let id ← env.nextId.modifyGet fun n => (n, n + 1)
  let w : Watch := { sock := c, deadline := ← IO.mkRef 0, sendDeadline := ← IO.mkRef 0, limit := ← IO.mkRef 0 }
  env.watches.atomically (modify (·.insert id w))
  try k w finally env.watches.atomically (modify (·.erase id))

/-- A client connection: plain TCP or TLS. -/
structure Link where
  /-- `none` = timed out, `some none` = closed. -/
  recv : Nat → Async (Option (Option ByteArray))
  send : ByteArray → Async Unit
  close : Async Unit
  /-- `http` or `https` -/
  scheme : Bytes
  /-- The SNI name the TLS handshake asked for (`none` on plain TCP, or without SNI). -/
  sni : Option Bytes := none
  /-- Set the connection's hard read limit (monotonic ms, 0 = none); see `Watch.limit`. -/
  limit : Nat → BaseIO Unit

def tcpLink (w : Watch) : Link where
  recv := recvW w
  send := sendW w
  close := do try w.sock.shutdown catch _ => pure ()
  scheme := b!"http"
  limit := w.limit.set

def tlsLink (t : LeanTLS.Server.Conn) (w : Watch) : Link where
  recv := t.read
  send := t.write
  close := do t.close; try w.sock.shutdown catch _ => pure ()
  scheme := b!"https"
  sni := t.serverName.map ofStr
  limit := w.limit.set

def sendB (c : Link) (b : Bytes) : Async Unit := c.send (bytesOf b)

def closeConn (c : Link) : Async Unit := do
  try c.close catch _ => pure ()

/-- Read from `c` while `connStep` says `readHead`; return the buffer and the first other step.
The head must be complete by `deadline` (monotonic ms, `headTimeoutMs`): a client that sends a
byte now and then cannot keep the connection open by doing so. `none`: the client closed or timed
out. -/
partial def readStep (c : Link) (buf : ByteArray) (scan deadline maxBody : Nat) :
    Async (Option (ByteArray × ConnStep)) := do
  match connStep buf scan maxBody with
  | .readHead k =>
    let now ← IO.monoMsNow
    if now ≥ deadline then return none
    match ← c.recv (deadline - now) with
    | some (some d) => readStep c (buf ++ d) k deadline maxBody
    | _ => return none
  | s => return some (buf, s)

/-- Read until the buffer holds `need` bytes (`ms` per read, nginx's `client_body_timeout`). -/
partial def readBody (c : Link) (buf : ByteArray) (need : Nat) (ms : Nat) :
    Async (Option ByteArray) := do
  if buf.size ≥ need then return some buf
  match ← c.recv ms with
  | some (some d) => readBody c (buf ++ d) need ms
  | _ => return none

/-- How reading a chunked request body ended. -/
inductive ChunkedRead where
  /-- The decoded body and the bytes after it (where the next request starts). -/
  | ok (body rest : ByteArray)
  /-- Refused with this status (400 malformed, 413 too large); the connection is closed. -/
  | refused (code : Nat)
  /-- The client closed or timed out. -/
  | gone

/-- Read a chunked request body: `chunkNext` decides everything (where the body ends and so where
the next request starts, what is data, the limit); this loop only feeds it each piece as it
arrives (`clientBodyTimeoutMs` per read) and collects the decoded bytes. `100 Continue` is sent
once, before the first wait, if the client asked for it. -/
partial def readChunked (c : Link) (limit : Nat) (wants100 : Bool) (st : ChunkSt) (total : Nat)
    (acc piece : ByteArray) : Async ChunkedRead := do
  let (v, out) := chunkNext limit st total piece
  let acc := if out.isEmpty then acc else acc ++ bytesOf out
  match v with
  | .done rest => return .ok acc rest
  | .refuse code => return .refused code
  | .more st' total' =>
    if wants100 then sendB c continueWire
    match ← c.recv clientBodyTimeoutMs with
    | some (some d) => readChunked c limit false st' total' acc d
    | _ => return .gone

/-! ## Responses -/

structure Out where
  status : Nat
  sent : Nat
  keep : Bool

/-- The `Date` value for `now`, formatted at most once a second. -/
def dateFor (env : Env) (now : Int) : BaseIO Bytes := do
  let (t, d) ← env.dateCache.get
  if t == now then return d
  let d := httpDate now
  env.dateCache.set (now, d)
  return d

def cacheMaxFile : Nat := 1048576
def cacheMaxBytes : Nat := 67108864

/-- Bytes of a file the router just `stat`ed with this size and mtime. Small files that have not
changed for 2 seconds are kept in memory, keyed by path and checked against size and mtime, so a
modified file is never served from the cache. -/
def readFileCached (env : Env) (path : String) (size : Nat) (mtime : Int) : IO ByteArray := do
  if size > cacheMaxFile then return ← IO.FS.readBinFile path
  let hit ← env.fileCache.atomically do
    return (← get).files.get? path |>.filter fun e => e.size == size && e.mtime == mtime
  if let some e := hit then return e.data
  let data ← IO.FS.readBinFile path
  if data.size == size && mtime + 2 ≤ (← nowSecs) then
    env.fileCache.atomically do
      let c ← get
      let c := if c.bytes + size > cacheMaxBytes then {} else c
      set { files := c.files.insert path { size, mtime, data }, bytes := c.bytes + size : FileCache }
  return data

/-- gzip of a file at `level`, cached next to the file's bytes when the file is cached. -/
def gzipCached (env : Env) (path : String) (size : Nat) (mtime : Int) (level : Nat) : IO ByteArray := do
  let hit ← env.fileCache.atomically do
    return ((← get).files.get? path).bind fun e =>
      if e.size == size && e.mtime == mtime then
        e.gz.bind fun (l, z) => if l == level then some z else none
      else none
  if let some z := hit then return z
  let data ← readFileCached env path size mtime
  let z := Zip.Native.GzipEncode.compress data level.toUInt8
  env.fileCache.atomically do
    let c ← get
    if let some e := c.files.get? path then
      if e.size == size && e.mtime == mtime then
        set { c with files := c.files.insert path { e with gz := some (level, z) },
                     bytes := c.bytes + z.size : FileCache }
  return z

/-- `Server` and `Date` (`baseHeaders`), with the cached date. -/
def baseHeadersIO (env : Env) : IO (List (Bytes × Bytes)) := do
  return baseHeaders env.http.serverTokens (← dateFor env (← nowSecs))

/-- `Server` and `Date` for the time `now`. -/
def baseHeadersAt (env : Env) (now : Int) : BaseIO (List (Bytes × Bytes)) := do
  return baseHeaders env.http.serverTokens (← dateFor env now)

/-- Send an in-memory response (`simpleWire`); `keep` is the pure `keepAfter` decision, and the
`Connection` header says the same. -/
def sendSimple (env : Env) (c : Link) (head : Bool) (keep : Bool) (code : Nat)
    (ctype : Bytes) (body : Bytes) (extra : List (Bytes × Bytes)) : Async Out := do
  sendB c (simpleWire head code (← baseHeadersIO env) ctype body (extra ++ [connHeader keep]))
  return { status := code, sent := if head || bodyless code || code == 205 then 0 else body.length, keep }

/-- Send an in-memory `Final` (`.simple`); other answers are not in-memory and send nothing. -/
def sendFinalSimple (env : Env) (c : Link) (head keep : Bool) : Final → Async Out
  | .simple code ct b ex => sendSimple env c head keep code ct b ex
  | _ => return { status := 444, sent := 0, keep := false }

/-- nginx's error page for `code`, with `Connection: close` (used where the request stream is in
doubt or the connection is closed anyway: framing errors, upstream failures). -/
def sendErrorPage (env : Env) (c : Link) (head : Bool) (code : Nat)
    (extra : List (Bytes × Bytes) := []) : Async Out :=
  let (ct, b) := errorBody code env.http.serverTokens
  sendSimple env c head false code ct b extra

/-- Read `len` bytes of a file starting at `off` (fewer if the file is shorter). -/
def readFileRange (path : String) (off len : Nat) : IO ByteArray := do
  let h ← IO.FS.Handle.mk path .read
  let mut skipped := 0
  while skipped < off do
    let chunk ← h.read (min (off - skipped) 1048576).toUSize
    if chunk.isEmpty then break
    skipped := skipped + chunk.size
  let mut out := ByteArray.empty
  while out.size < len do
    let chunk ← h.read (min (len - out.size) 262144).toUSize
    if chunk.isEmpty then break
    out := out ++ (if out.size + chunk.size > len then chunk.extract 0 (len - out.size) else chunk)
  return out

/-- Send `len` bytes of a file starting at `off`. Returns the number of bytes sent.
Lean 4.35's `IO.FS.Handle` has no seek, so the offset of a range request is skipped by reading,
in 1 MiB chunks (one read per MiB; no extern shim for `lseek`). -/
def sendFileRange (c : Link) (path : String) (off len : Nat) : Async Nat := do
  let h ← IO.FS.Handle.mk path .read
  let mut skipped := 0
  while skipped < off do
    let chunk ← h.read (min (off - skipped) 1048576).toUSize
    if chunk.isEmpty then break
    skipped := skipped + chunk.size
  let mut left := len
  while left > 0 do
    let chunk ← h.read (min left 262144).toUSize
    if chunk.isEmpty then break
    let chunk := if chunk.size > left then chunk.extract 0 left else chunk
    c.send chunk
    left := left - chunk.size
  return len - left

/-! ## Reverse proxy -/

/-- nginx's default `proxy_connect_timeout` (the directive is accepted but not parsed). -/
def connectTimeoutMs : Std.Time.Millisecond.Offset := 60000

/-- Resolve and connect, giving up after `connectTimeoutMs`. -/
def connectUpstream (up : Upstream) : Async TCP.Socket.Client := do
  let addrs ← DNS.getAddrInfo up.host (toString up.port)
  let ip ← match addrs.find? (·.family == .ipv4), addrs[0]? with
    | some a, _ => pure a
    | none, some a => pure a
    | none, none => throw <| IO.userError s!"no address for {up.host}"
  let sa : SocketAddress := match ip with
    | .v4 a => .v4 { addr := a, port := up.port.toUInt16 }
    | .v6 a => .v6 { addr := a, port := up.port.toUInt16 }
  let sock ← TCP.Socket.Client.mk
  let ok ← Async.race (do sock.connect sa; pure true) (do Std.Async.sleep connectTimeoutMs; pure false)
  unless ok do
    try sock.shutdown catch _ => pure ()
    throw <| IO.userError "connection timed out"
  return sock

inductive UpHead where
  | ok (head : ByteArray) (rest : ByteArray)
  | closed
  | timeout
  | tooLarge

/-- Read an upstream response head: `upHeadStep` says whether the bytes so far hold one. -/
partial def readUpHead (c : Link) (buf : ByteArray) (scan deadline : Nat) : Async UpHead := do
  match upHeadStep buf scan with
  | .head h rest => pure (.ok h rest)
  | .tooLarge => pure .tooLarge
  | .more k =>
    let now ← IO.monoMsNow
    if now ≥ deadline then return .timeout
    match ← c.recv (deadline - now) with
    | none => pure .timeout
    | some none => pure .closed
    | some (some d) => readUpHead c (buf ++ d) k deadline

/-- Send what `RelaySt.feed` said to send of the piece `d`; the number of bytes sent. -/
def sendRelayOut (c : Link) (d : ByteArray) : RelayOut → Async Nat
  | .prefix k => do
    let k := min k d.size
    if k > 0 then c.send (if k == d.size then d else d.extract 0 k)
    return k
  | .data b => do
    unless b.isEmpty do sendB c b
    return b.length

/-- Relay an upstream body: feed `piece` to `RelaySt.feed`, send what it says, and read the next
piece (`upstreamTimeoutMs`) while the state is `waiting`. `(sent, complete)`: complete only when
the body, as its framing delimits it, was sent whole (`RelaySt.complete`). -/
partial def relayLoop (up c : Link) (st : RelaySt) (piece : ByteArray) (acc : Nat) :
    Async (Nat × Bool) := do
  if !st.waiting then return (acc, st.complete)
  let (st', out) := st.feed piece
  let n ← sendRelayOut c piece out
  if !st'.waiting then return (acc + n, st'.complete)
  match ← up.recv upstreamTimeoutMs with
  | some (some d) => relayLoop up c st' d (acc + n)
  | some none => return (acc + n, st'.close.complete)
  | none => return (acc + n, false)

/-- Send the chunk `RelaySt.feedChunked` says for the piece `d`: the size line, the data, CRLF
(`chunkWire`), then the last chunk if the body ended. The data goes out as the piece's own bytes
when it is a prefix of the piece (no copy). The number of data bytes sent. -/
def sendRelayChunk (c : Link) (d : ByteArray) (out : RelayOut) (fin : Bool) : Async Nat := do
  let n ← match out with
    | .prefix k =>
      let k := min k d.size
      if k > 0 then
        sendB c (chunkHead k)
        c.send (if k == d.size then d else d.extract 0 k)
        sendB c crlf
      pure k
    | .data b =>
      unless b.isEmpty do sendB c (chunkWire b)
      pure b.length
  if fin then sendB c lastChunk
  return n

/-- `relayLoop` for a client that gets the body chunked (`chunkOut`): every piece of data is a
chunk, and the last chunk is sent only when the body ended as its framing says
(`RelaySt.feedChunked`, `RelaySt.eofChunked`); a cut-short body ends without it. -/
partial def relayLoopChunked (up c : Link) (st : RelaySt) (piece : ByteArray) (acc : Nat) :
    Async (Nat × Bool) := do
  if !st.waiting then return (acc, st.complete)
  let (st', out) := st.feed piece
  let n ← sendRelayChunk c piece out st'.complete
  if !st'.waiting then return (acc + n, st'.complete)
  match ← up.recv upstreamTimeoutMs with
  | some (some d) => relayLoopChunked up c st' d (acc + n)
  | some none =>
    let (st'', last) := st'.eofChunked
    unless last.isEmpty do sendB c last
    return (acc + n, st''.complete)
  | none => return (acc + n, false)

/-- Relay the body (`relayMode`), starting with the bytes read after the head; chunked for the
client when `chunked`. Errors on either side end the relay (incomplete); the caller then closes
both connections. -/
def relayBody (up c : Link) (mode : RelayMode) (rest : ByteArray) (chunked : Bool) :
    Async (Nat × Bool) := do
  try
    if chunked then relayLoopChunked up c (RelaySt.start mode) rest 0
    else relayLoop up c (RelaySt.start mode) rest 0
  catch _ => return (0, false)

/-- Proxy a request: `proxyPlan` decides (508 for a request that already went through this
server, the `OPTIONS`/`Max-Forwards: 0` answer, or the fields to forward), then `proxyHead` + body
to the upstream; interim (1xx) answers are relayed as `interimWire` says, the final one with
`clientFields`. Once the head is sent to the client, no other response is ever written on this
connection: a failure while relaying closes it. -/
def proxyRequest (env : Env) (c : Link) (req : Request) (body : ByteArray)
    (up : Upstream) (target method : Bytes) (adds sets : List (Bytes × Bytes)) (vars : Vars) :
    Async Out := do
  let head := req.method == b!"HEAD"
  let ka := env.http.keepaliveTimeout
  let fields ← match proxyPlan env.via req.minor method (upstreamHost up) req.headers body.size
      (proxyLookup req.headers vars up) sets with
    | .forward fs => pure fs
    | .loop =>
      eprintln s!"request loop detected: Via already names this server, not forwarded to {up.host}:{up.port}"
      return ← sendErrorPage env c head 508
    | .badMaxForwards => return ← sendErrorPage env c head 400
    | .options => return ← sendSimple env c head (keepAfter ka req 200 true) 200 b!"text/plain" [] []
  let upSock? ← try (some <$> connectUpstream up) catch e => do
    eprintln s!"connect() to {up.host}:{up.port} failed ({e}) while connecting to upstream"
    pure none
  let some sock := upSock? | sendErrorPage env c head 502
  withWatch env sock fun uw => do
  let us := tcpLink uw
  let headSent ← IO.mkRef false
  try
    us.send (bytesOf (proxyHead method target fields) ++ body)
    let deadline := (← IO.monoMsNow) + upstreamTimeoutMs
    let mut buf := ByteArray.empty
    let mut res : Except UpFailure (Nat × List (Bytes × Bytes) × UpFrame × ByteArray) := .error .bad
    for _ in [0:maxInterim] do
      match ← readUpHead us buf 0 deadline with
      | .ok h rest =>
        match upstreamVerdict h.toList with
        | .interim code ihs =>
          let w := interimWire req.minor code ihs
          unless w.isEmpty do sendB c w
          buf := rest
        | .final code hs fr => res := .ok (code, hs, fr, rest); break
        | .bad => res := .error .bad; break
      | .timeout => res := .error .timeout; break
      | .closed => res := .error .closed; break
      | .tooLarge => res := .error .tooLarge; break
    match res with
    | .error e => closeConn us; sendErrorPage env c head (upstreamErrorCode e)
    | .ok (code, hs, fr, rest) =>
      let chunked := chunkOut req.minor head fr
      let keep := keepAfter ka req code (fr.delimited || chunked)
      sendB c (renderHead code (relayFields (← baseHeadersIO env) code hs fr adds keep chunked))
      headSent.set true
      let (n, complete) ← relayBody us c (relayMode head fr) rest chunked
      closeConn us
      return { status := code, sent := n,
               keep := keepAfter ka req code ((fr.delimited || chunked) && complete) }
  catch e =>
    eprintln s!"upstream {up.host}:{up.port}: {e}"
    closeConn us
    if ← headSent.get then return { status := 502, sent := 0, keep := false }
    sendErrorPage env c head 502

/-! ## Request handling -/

/-- `19/Nov/2026:10:00:00 +0000` -/
def logTime (t : Int) : String :=
  let s := t.toNat
  let (y, m, d) := civil (s / 86400)
  let rem := s % 86400
  toStr (pad2 d ++ [47] ++ monthNames.getD (m - 1) [] ++ [47] ++ decDigits y ++ [58] ++
    pad2 (rem / 3600) ++ [58] ++ pad2 (rem % 3600 / 60) ++ [58] ++ pad2 (rem % 60)) ++ " +0000"

def accessLog (env : Env) (peer : String) (reqLine : Bytes) (req? : Option Request) (o : Out) :
    IO Unit := do
  let some m := env.log | return
  let hdr (n : Bytes) : Option Bytes := req?.bind (header? ·.headers n)
  let line := accessLine (ofStr peer) (ofStr (logTime (← nowSecs))) reqLine o.status o.sent
    (hdr b!"referer") (hdr b!"user-agent")
  m.atomically do
    let h ← get
    h.write (bytesOf line)
    h.flush

/-- Answer the stat questions of a serve program. -/
def runServe (caseless : List Bytes) : SStep → IO Final
  | .done f => pure f
  | .stat p k => do
    let r ← statPath caseless p
    runServe caseless (k r)

/-- Send a file answer as `filePlan` says. One clock reading is both the `Date` and the `now` of
`filePlan`, so `Last-Modified` is never later than `Date`. -/
partial def sendFile (env : Env) (c : Link) (req : Request) (path : Bytes) (size : Nat) (mtime : Int)
    (eff : Settings) (err : Option (Nat × List (Bytes × Bytes))) : Async Out := do
  let head := req.method == b!"HEAD"
  let ka := env.http.keepaliveTimeout
  -- `statPath` only reports paths that are valid UTF-8, so this is never taken
  let some pathS := toStrStrict? path | sendErrorPage env c head 500
  let now ← nowSecs
  let base ← baseHeadersAt env now
  match filePlan env.http.types req path size mtime now eff err with
  | .gzip level hdrs sendBody =>
    let z ← gzipCached env pathS size mtime level
    let keep := keepAfter ka req 200 true
    sendB c (renderHead 200 (base ++ hdrs z.size ++ [connHeader keep]))
    if sendBody then c.send z
    return { status := 200, sent := if sendBody then z.size else 0, keep }
  | .page code ex =>
    let (ct, pg) := errorBody code env.http.serverTokens
    sendSimple env c head (keepAfter ka req code true) code ct pg ex
  | .multipart mime fsize hs ps sendBody =>
    let datas ← ps.mapM fun (a, b) => do pure (← readFileRange pathS a (b + 1 - a)).toList
    let seed ← env.boundarySeq.get
    match multipartAnswer seed mime fsize ps datas with
    | some (k, fs, body) =>
      env.boundarySeq.set (k + 1)
      let keep := keepAfter ka req 206 true
      sendB c (renderHead 206 (base ++ fs ++ hs ++ [connHeader keep]) ++ (if sendBody then body else []))
      return { status := 206, sent := if sendBody then body.length else 0, keep }
    | none =>
      -- the file changed while it was read (or no boundary was free): the whole file instead
      sendFile env c { req with headers := req.headers.filter (·.1 != b!"range") } path size mtime eff err
  | .plain st hs body =>
    let keep := keepAfter ka req st true
    let hdr := renderHead st (base ++ hs ++ [connHeader keep])
    match body with
    | some (off, len) =>
      -- small whole files: header and body in one write (one event-loop operation)
      if off == 0 && len == size && size ≤ 65536 then
        let data ← readFileCached env pathS size mtime
        if data.size == size then
          c.send (bytesOf hdr ++ data)
          return { status := st, sent := size, keep }
      sendB c hdr
      let n ← sendFileRange c pathS off len
      return { status := st, sent := n, keep := keepAfter ka req st (n == len) }
    | none => sendB c hdr; return { status := st, sent := 0, keep }

/-- The request's answer with `limit_req`/`limit_conn` applied: run `answerRequest` with the gates
decided so far (`withGates`); on `Final.limit`, ask the limiter (`limitDecide`, under its mutex,
with its never-decreasing clock), record the `limit_conn` places taken in `held`, wait the delay
`limit_req` asked for, and run again. Each question decides at least one gate, so two questions
suffice; a third is answered 500. -/
partial def serveGated (env : Env) (port : Nat) (peer : String) (client : ClientAddr) (c : Link)
    (req : Request) (held : IO.Ref (List LimitConn)) (g : Gates) (left : Nat) : Async Final := do
  let f ← runServe env.caseless
    (answerRequest env.http port (c.scheme == b!"https") c.sni req
      (withGates g (requestVars port (ofStr peer) client c.scheme req)) (usersFor env.users))
  match f with
  | .limit ask hop =>
    if left == 0 then return errorFinal env.http 500 []
    let now ← IO.monoMsNow
    let (rg, cg, delay, took) ← env.limiter.atomically do
      let (lim, last) ← get
      let t := max now last
      let (lim', rg, cg, d, took) := limitDecide env.http.reqZones env.http.connZones lim client t ask g.req g.conn
      set (lim', t)
      return (rg, cg, d, took)
    held.modify (· ++ took)
    if delay > 0 then Std.Async.sleep (.ofNat delay)
    serveGated env port peer client c req held (g.after hop rg cg) (left - 1)
  | f => return f

/-- Serve one parsed request: `answerRequest` decides (421 for a misdirected request, internal
redirects, `error_page`, at most `maxHops` hops, preconditions, `limit_req`/`limit_conn` through
`serveGated`), this function only moves the bytes. The `limit_conn` places the request took are
given back when it is finished, however it ends (`connFree`). -/
def handle (env : Env) (port : Nat) (peer : String) (client : ClientAddr) (c : Link) (req : Request)
    (body : ByteArray) : Async Out := do
  let held ← IO.mkRef ([] : List LimitConn)
  try handleGated env port peer client c req body held
  finally
    let took ← held.get
    unless took.isEmpty do
      env.limiter.atomically (modify fun st => (connFree env.http.connZones st.1 client took, st.2))

where
  handleGated (env : Env) (port : Nat) (peer : String) (client : ClientAddr) (c : Link) (req : Request)
      (body : ByteArray) (held : IO.Ref (List LimitConn)) : Async Out := do
  let head := req.method == b!"HEAD"
  let ka := env.http.keepaliveTimeout
  let f ← serveGated env port peer client c req held {} 3
  let f ← match f with
    | .cycle uri => do eprintln (toStr (cycleLogLine uri)); pure (cycleFinal env.http)
    | f => pure f
  match f with
  | .simple code ct b ex => sendSimple env c head (keepAfter ka req code true) code ct b ex
  | .listing dir uri code ex =>
    let es ← listDir dir
    sendSimple env c head (keepAfter ka req code true) code b!"text/html" (autoindexPage uri es) ex
  | .file path size mtime eff err => sendFile env c req path size mtime eff err
  | .proxy up target method fwd adds sets pv =>
    proxyRequest env c req (if fwd then body else .empty) up target method adds sets pv
  | .close | .cycle _ | .limit .. => return { status := 444, sent := 0, keep := false }

/-- The connection loop: I/O around `connStep`, which makes every decision. It reads while the
step says `readHead` (until `headTimeoutMs`) or `readBody`, answers `serve` and continues with
exactly the step's `rest` when the answer keeps the connection open (`keepAfter`), reads a chunked
body with `chunkNext` (which gives the rest), and sends `refuse` and closes. -/
partial def connLoop (env : Env) (port : Nat) (peer : String) (client : ClientAddr) (c : Link)
    (buf : ByteArray) (first : Bool) : Async Unit := do
  let deadline := (← IO.monoMsNow) + headTimeoutMs env.http first
  let maxBody := bodyLimit env.http
  c.limit deadline
  let res ← readStep c buf 0 deadline maxBody
  c.limit 0
  let some (buf, s) := res | closeConn c
  -- a pending body: 100 Continue if asked (RFC 9110 §10.1.1), then read it and step again
  let s ← match s with
    | .readBody req need =>
      if req.wants100Continue then sendB c continueWire
      match ← readBody c buf need clientBodyTimeoutMs with
      | some all => pure (connStep all 0 maxBody)
      | none => pure s
    | s => pure s
  match s with
  | .serve req line body rest =>
    let o ← handle env port peer client c req body
    accessLog env peer line (some req) o
    if o.keep then connLoop env port peer client c rest false else closeConn c
  | .chunked req line piece =>
    match ← readChunked c maxBody req.wants100Continue .start 0 .empty piece with
    | .ok body rest =>
      let o ← handle env port peer client c req body
      accessLog env peer line (some req) o
      if o.keep then connLoop env port peer client c rest false else closeConn c
    | .refused code =>
      let o ← sendErrorPage env c (req.method == b!"HEAD") code
      accessLog env peer line (some req) o
      closeConn c
    | .gone => closeConn c
  | .refuse code headOnly req line =>
    let o ← sendErrorPage env c headOnly code
    accessLog env peer line req o
    closeConn c
  | .readHead _ | .readBody .. => closeConn c

/-- The TLS identity for an SNI name on `port` (`pickIdentityBy`): `certServer`'s, else the first
on the port that has one. -/
def pickIdentity (env : Env) (port : Nat) (sni : Option String) : Option LeanTLS.Server.Identity :=
  pickIdentityBy (fun sv => (env.idents[sv.idx]?).join) env.http.servers port (sni.map ofStr)

def serveConn (env : Env) (port : Nat) (ssl : Bool) (c : TCP.Socket.Client) : Async Unit :=
  withWatch env c fun w => do
  -- only the servers of the local address the client connected to (`Config.atLocal`, R24)
  let la ← try (clientOf <$> c.getSockName) catch _ => pure .unknown
  let env := { env with cfg := env.cfg.atLocal la port }
  let sa ← try (some <$> c.getPeerName) catch _ => pure none
  let peer := (sa.map addrString).getD "-"
  -- the TCP peer: behind a load balancer this is the balancer (no `set_real_ip_from`)
  let client := (sa.map clientOf).getD .unknown
  let plain := tcpLink w
  if !ssl then
    try connLoop env port peer client plain .empty true
    catch _ => closeConn plain
    return
  let tr : LeanTLS.Server.Transport := { recv := recvW w, send := sendW w }
  try
    -- the whole handshake within 60 s, however slowly its records arrive
    w.limit.set ((← IO.monoMsNow) + clientHeaderTimeoutMs)
    match ← LeanTLS.Server.accept tr (pickIdentity env port) clientHeaderTimeoutMs with
    | .tls t => w.limit.set 0; connLoop env port peer client (tlsLink t w) .empty true
    | .plain _ =>
      let o ← sendFinalSimple env plain false false (plainOnTlsFinal env.http)
      accessLog env peer [] none o
      closeConn plain
    | .failed _ => closeConn plain
  catch _ => closeConn plain

/-! ## Listeners and main -/

/-- `bind` with SO_REUSEPORT, so every worker process can listen on the same port (Linux; elsewhere
libuv reports "operation not supported"). Implemented in `c/reuseport.c` until Lean's `Std.Async`
has it (leanprover/lean4#16687). -/
@[extern "lnginx_tcp_bind_reuseport"]
opaque bindReusePortNative (socket : @& Std.Internal.UV.TCP.Socket) (addr : @& SocketAddress) : IO Unit

structure Bound where
  sock : TCP.Socket.Server
  port : Nat
  ssl : Bool
  label : String

def bindListen (reusePort : Bool) (l : Listen) : IO Bound := do
  let addrS := l.addr.getD "0.0.0.0"
  let sa : SocketAddress ←
    match IPv4Addr.ofString addrS with
    | some a => pure (.v4 { addr := a, port := l.port.toUInt16 })
    | none => match IPv6Addr.ofString addrS with
      | some a => pure (.v6 { addr := a, port := l.port.toUInt16 })
      | none => throw (IO.userError s!"host not found in \"{addrS}:{l.port}\" of the \"listen\" directive")
  let s ← TCP.Socket.Server.mk
  try
    if reusePort then bindReusePortNative s.native sa else s.bind sa
    s.listen 511
  catch e => throw (IO.userError s!"bind() to {addrS}:{l.port} failed ({e})")
  let shown := if addrS == "0.0.0.0" then "localhost" else if addrS.contains ':' then s!"[{addrS}]" else addrS
  let scheme := if l.ssl then "https" else "http"
  return { sock := s, port := l.port, ssl := l.ssl, label := s!"{scheme}://{shown}:{l.port}/" }

partial def acceptLoop (env : Env) (b : Bound) : Async Unit := do
  let c ← try (some <$> b.sock.accept) catch e => do eprintln s!"accept() failed ({e})"; pure none
  if let some c := c then
    let n ← env.active.modifyGet fun n => (n, n + 1)
    if n ≥ env.cfg.workerConnections then
      env.active.modify (· - 1)
      eprintln s!"{env.cfg.workerConnections} worker_connections are not enough"
      try c.shutdown catch _ => pure ()
    else
      background do
        try serveConn env b.port b.ssl c
        finally env.active.modify (· - 1)
  acceptLoop env b

def usage : String :=
"Usage: lnginx [-?hvVt] [-p prefix] [-c filename]

Options:
  -?,-h         : this help
  -v            : show version and exit
  -V            : show version and what is verified, then exit
  -t            : test configuration and exit
  -p prefix     : set prefix path (default: current directory)
  -c filename   : set configuration file (default: conf/nginx.conf)
"

structure Opts where
  pfx : Option String := none
  conf : Option String := none
  test : Bool := false

def parseOpts : List String → Opts → Except String (Option Opts)
  | [], o => .ok (some o)
  | "-p" :: p :: rest, o => parseOpts rest { o with pfx := some p }
  | "-c" :: f :: rest, o => parseOpts rest { o with conf := some f }
  | "-t" :: rest, o => parseOpts rest { o with test := true }
  | a :: _, _ =>
    if a == "-h" || a == "-?" || a == "--help" || a == "-v" || a == "-V" then .ok none
    else .error s!"invalid option: \"{a}\""

def absPath (cwd : System.FilePath) (p : String) : String :=
  if p.startsWith "/" then p else (cwd / p).toString

def main (args : List String) : IO UInt32 := do
  if args.contains "-v" || args.contains "-V" then
    IO.println s!"lnginx version: leannginx/{version} (Lean 4, compiled to C)"
    if args.contains "-V" then
      IO.println "verified (lake build): request parsing, path normalisation, location matching,\n  regex matching, file confinement under root/alias, header sanitising, byte ranges\n  (see LeanNginx/Spec.lean)\nTLS 1.3 server: LeanTLS (ChaCha20-Poly1305, X25519/P-256, ECDSA P-256 or RSA-PSS certificates)\ngzip: lean-zip (decompress (compress x) = x, proved)"
    return 0
  let opts ← match parseOpts args {} with
    | .ok (some o) => pure o
    | .ok none => IO.print usage; return 0
    | .error e => eprintln e; IO.eprint usage; return 1
  let cwd ← IO.currentDir
  let pfx : String := String.ofList ((match opts.pfx with | some p => absPath cwd p | none => cwd.toString).toList.reverse.dropWhile (· == '/')).reverse
  let pfx : String := if pfx.isEmpty then "/" else pfx
  let pfxPath : System.FilePath := pfx
  let confFile := match opts.conf with
    | some f => absPath cwd f
    | none => (pfxPath / "conf" / "nginx.conf").toString
  let (cfg, warns) ← try loadConfig pfx confFile catch e => do
    eprintln s!"[emerg] {e}"
    if opts.test then eprintln s!"configuration file {confFile} test failed"
    return 1
  for w in warns do eprintln s!"[warn] {w} in {confFile}"
  if opts.test then
    eprintln s!"the configuration file {confFile} syntax is ok"
    eprintln s!"configuration file {confFile} test is successful"
    return 0
  if cfg.http.servers.isEmpty then
    eprintln "[emerg] no \"server\" blocks in the \"http\" block"; return 1
  -- access log
  let log ← match cfg.http.accessLog with
    | none => pure none
    | some p =>
      let path := toStr (resolveIn (ofStr pfx) p)
      try
        if let some dir := (path : System.FilePath).parent then IO.FS.createDirAll dir
        let h ← IO.FS.Handle.mk path .append
        some <$> Std.Mutex.new h
      catch e =>
        eprintln s!"[warn] cannot open access log \"{path}\" ({e}), logging disabled"
        pure none
  -- TLS identities for servers with `listen … ssl` (paths relative to the configuration directory)
  let confDir := ofStr (((confFile : System.FilePath).parent.getD ".").toString)
  let mut idents : Array (Option LeanTLS.Server.Identity) := #[]
  for sv in cfg.http.servers do
    if sv.listens.any (·.ssl) then
      let eff := sv.s.merge cfg.http.s
      let (some certP, some keyP) := (eff.sslCert, eff.sslKey) | do
        eprintln s!"[emerg] no \"ssl_certificate\"/\"ssl_certificate_key\" for a server with \"listen ... ssl\" in {confFile}"
        return 1
      let certF := toStr (resolveIn confDir certP)
      let keyF := toStr (resolveIn confDir keyP)
      let read (f : String) : IO (Option String) := try some <$> IO.FS.readFile f catch e => do
        eprintln s!"[emerg] cannot load certificate \"{f}\": {e}"; pure none
      let (some certPem, some keyPem) := (← read certF, ← read keyF) | return 1
      match LeanTLS.Server.Identity.ofPem certPem keyPem with
      | .ok i => idents := idents.push (some i)
      | .error e => eprintln s!"[emerg] cannot load certificate \"{certF}\" / key \"{keyF}\": {e}"; return 1
    else idents := idents.push none
  -- worker processes: with `worker_processes` > 1 this process becomes the master, starts the
  -- workers (this binary again, marked by LNGINX_WORKER) and waits; each worker binds its own
  -- listening sockets with SO_REUSEPORT and the kernel spreads connections over them.
  let isWorker := (← IO.getEnv "LNGINX_WORKER").isSome
  -- the `Via` pseudonym: random per start, passed to the worker processes (LNGINX_VIA), so a
  -- request that comes back to any of them is recognised (`proxyPlan`)
  let via ← match ← IO.getEnv "LNGINX_VIA" with
    | some v => pure v
    | none => do
      let r ← IO.getRandomBytes 8
      pure ("lnginx-" ++ toStr (r.toList.flatMap fun x => if x < 16 then 48 :: hexDigitsB x.toNat else hexDigitsB x.toNat))
  let mut nWorkers := match cfg.workers with
    | some n => n
    | none => max 1 (System.Platform.Internal.getHardwareConcurrency ()).toNat
  if nWorkers > 1 && !isWorker && !System.Platform.isLinux then
    eprintln s!"[warn] worker_processes {nWorkers}: SO_REUSEPORT load balancing needs Linux, running one process"
    nWorkers := 1
  if nWorkers > 1 && !isWorker then
    let exe ← IO.appPath
    IO.eprintln s!"leannginx/{version}: master, starting {nWorkers} worker processes"
    let mut kids : Array (IO.Process.Child {}) := #[]
    for i in [0:nWorkers] do
      let workerEnv := #[("LNGINX_WORKER", some (toString i)), ("LNGINX_VIA", some via)]
      let kid ← IO.Process.spawn { cmd := exe.toString, args := args.toArray, env := workerEnv }
      kids := kids.push kid
    let mut rc : UInt32 := 0
    for k in kids do
      let c ← k.wait
      if c != 0 then rc := c
    return rc
  let quiet := isWorker && (← IO.getEnv "LNGINX_WORKER") != some "0"
  -- auth_basic_user_file: read once at startup (paths relative to the configuration directory)
  let allSettings := cfg.http.s :: cfg.http.servers.flatMap (fun sv => sv.s :: sv.locations.map (·.s))
  let mut userFiles : List (Bytes × Bytes) := []
  for p in (allSettings.filterMap (·.authUserFile)).eraseDups do
    let f := toStr (resolveIn confDir p)
    try userFiles := userFiles ++ [(p, (← IO.FS.readBinFile f).toList)]
    catch e => eprintln s!"[warn] cannot read auth_basic_user_file \"{f}\" ({e}): access is refused"
  let users := userTable userFiles
  -- directories that `root`/`alias` serve from and that sit on a case-insensitive file system
  let dirs := (cfg.http.s.root.toList ++ cfg.http.servers.flatMap fun sv =>
    sv.s.root.toList ++ sv.locations.flatMap fun l => l.s.root.toList ++ l.alias.toList ++
      -- an alias the URI may continue (`aliasSplit`) serves from its own directory too
      (l.alias.bind fun a => (aliasSplit l a).map (·.1)).toList).map dropTrailingSlash
  let mut caseless := []
  for d in dirs.eraseDups do
    if ← caselessDir d then caseless := d :: caseless
  unless caseless.isEmpty || quiet do
    IO.eprintln s!"  case-insensitive file system under {caseless.map toStr}: file names must match exactly"
  -- the limiter's hashing seed (which list of a zone a client lands in), random per start
  let limitSeed := (← IO.getRandomBytes 8).foldl (fun n b => n * 256 + b.toNat) 0
  let env : Env := { cfg, log, idents, users, caseless, watches := ← Std.Mutex.new {}, active := ← IO.mkRef 0, nextId := ← IO.mkRef 0,
                     dateCache := ← IO.mkRef (0, []), fileCache := ← Std.Mutex.new {}, boundarySeq := ← IO.mkRef 1,
                     via := ofStr via,
                     limiter := ← Std.Mutex.new (Limiter.init limitSeed cfg.http.reqZones cfg.http.connZones, 0) }
  -- listeners: one socket per distinct address:port (TLS if any `listen` on it says `ssl`)
  let listens := cfg.http.servers.flatMap (·.listens)
  let uniq := listens.foldl (fun acc l =>
    if acc.any (fun x => x.addr == l.addr && x.port == l.port) then
      acc.map fun x => if x.addr == l.addr && x.port == l.port then { x with ssl := x.ssl || l.ssl } else x
    else acc ++ [l]) []
  let mut bound := #[]
  for l in uniq do
    try bound := bound.push (← bindListen isWorker l)
    catch e => eprintln s!"[emerg] {e}"; return 1
  unless quiet do
    IO.eprintln s!"leannginx/{version}: prefix {pfx}, configuration {confFile}"
    for b in bound do IO.eprintln s!"  listening on {b.label}"
    IO.eprintln "  (Ctrl-C to stop)"
  let loops : Async Unit := do
    match bound.toList with
    | [] => pure ()
    | b :: bs =>
      background (sweeper env.watches)
      for x in bs do background (acceptLoop env x)
      acceptLoop env b
  loops.block
  return 0
