import LeanNginx.Prefix
import LeanNginx.Proxy
import LeanNginx.ProxyManners
import LeanNginx.Serve
import LeanNginx.Shell
import LeanNginx.TlsLink
import LeanTLS.Server
import Zip.Native.Gzip
import Std.Async
import Std.Data.HashMap
/-!
# lnginx — the IO shell

What is about the operating system lives here: sockets and their deadlines (`recvW`, `sendW`, the
`sweeper` watchdog, `abortSocket`), the TLS handshake and records (LeanTLS), `stat` with exact
names on case-insensitive file systems (`statPath`), the small-file cache, the clocks, the logs,
DNS and `connect`, listeners and worker processes, configuration loading (`include`).

The connection loop itself (reading requests, answering them, files, the reverse proxy, the
relay, the access log) is `LeanNginx/Shell.lean`, generic over these effects: `serveConn` below
hands it `ioOps` and the connection's `Shell.Link`, and `Shell.serveConn` runs. The same generic
functions, run over a pure model of the effects, are what `LeanNginx/SpecShell.lean` proves
(R43–R46); every decision they make is a pure function with a spec (`connStep`, `chunkNext`,
`answerRequest`, `filePlan`, `proxyPlan`, `upHeadStep`, `upstreamVerdict`, `RelaySt.feed`, …).

Networking uses Lean's built-in `Std.Async` (libuv); TLS 1.3 comes from LeanTLS
(`LeanTLS.Server`). Hand-written C: `SRC/NATIVE/reuseport.c` (SO_REUSEPORT bind and the socket abort of
`send_timeout`; each function's contract is stated there) and lean-zip's C files, which the gzip
path links; everything else is Lean or compiler-generated.
-/open Std.Async Std.Net LeanNginx

def version : String := "0.1.0"

/-! ## Small helpers -/

def nowSecs : IO Int := return (← Std.Time.Timestamp.now).toSecondsSinceUnixEpoch.val

def eprintln (s : String) : IO Unit := IO.eprintln s!"lnginx: {s}"

def addrString : SocketAddress → String
  | .v4 a => (IPAddr.v4 a.addr).toString
  | .v6 a => (IPAddr.v6 a.addr).toString

/-! ## Configuration loading -/

/-- The files an `include` pattern names: with `*` in the file name, the directory's entries that
`includeMatch` accepts, sorted (as glob(3) sorts them in the C locale); otherwise the path itself. -/
def globFiles (path : String) : IO (List String) := do
  let fp : System.FilePath := path
  match fp.fileName with
  | some fn =>
    if fn.contains '*' then
      let dir := fp.parent.getD "."
      let entries ← dir.readDir
      let names := entries.toList.map (·.fileName) |>.filter (fun n => includeMatch (ofStr fn) (ofStr n))
        |>.mergeSort (· ≤ ·)
      return names.map fun (n : String) => (dir / n).toString
    else return [path]
  | none => return [path]

/-- Replace each `include` by the directives of the files it names. An `include` with a block, or
with a pattern leannginx would not expand exactly as nginx (`includePatternOk`), is refused:
nothing in it is silently dropped. -/
partial def expandIncludes (confDir : Bytes) (depth : Nat) : List Directive → IO (List Directive)
  | [] => pure []
  | d :: ds => do
    let rest ← expandIncludes confDir depth ds
    if d.name == b!"include" then
      if depth > 10 then throw (IO.userError "include nesting too deep")
      if d.block.isSome then throw (IO.userError "directive \"include\" is not terminated by \";\"")
      let [pat] := d.args | throw (IO.userError "invalid number of arguments in \"include\" directive")
      unless includePatternOk pat do
        throw (IO.userError s!"\"include\" pattern \"{toStr pat}\" is not supported by leannginx: only \"*\" in the file name is expanded (not \"?\", \"[\" or \"\\\", and not \"*\" in a directory name)")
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
  /-- The `limit_req`/`limit_conn` zones and the latest clock reading the limiter used (`LimState`).
  Changed only by `limTrans` (the shell's `Ops.limit` calls), under the mutex, so the calls of all
  connections are one sequence in time order, as `limit_req_window` assumes. -/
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

/-- Make the kernel fail a pending write on this socket (see `SRC/NATIVE/reuseport.c`). -/
@[extern "lnginx_tcp_abort"]
opaque abortSocket (socket : @& Std.Internal.UV.TCP.Socket) : IO Unit

/-- Send with nginx's `send_timeout`: a write that makes no progress for 60 s (a client that does
not read) is failed by the watchdog, which closes the connection.

The deadline is per write call, not per progress as in nginx: a call must finish within 60 s.
Calls are bounded (file bodies go out in 256 KiB pieces, `Shell.sendPieces`; in-memory bodies are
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

/-- Register a socket with the watchdog; returns its watch and its registry key. -/
def watch (env : Env) (c : TCP.Socket.Client) : BaseIO (Watch × Nat) := do
  let id ← env.nextId.modifyGet fun n => (n, n + 1)
  let w : Watch := { sock := c, deadline := ← IO.mkRef 0, sendDeadline := ← IO.mkRef 0, limit := ← IO.mkRef 0 }
  env.watches.atomically (modify (·.insert id w))
  return (w, id)

def unwatch (env : Env) (id : Nat) : BaseIO Unit :=
  env.watches.atomically (modify (·.erase id))

/-- Register a socket with the watchdog for the duration of `k`. -/
def withWatch (env : Env) (c : TCP.Socket.Client) (k : Watch → Async α) : Async α := do
  let (w, id) ← watch env c
  try k w finally unwatch env id

/-- A plain TCP connection (`Shell.Link`). -/
def tcpLink (w : Watch) : Shell.Link Async where
  recv := recvW w
  send := sendW w
  close := do try w.sock.shutdown catch _ => pure ()
  scheme := b!"http"
  limit n := w.limit.set n

/-- A TLS connection (`tlsLinkOf`, `LeanNginx/TlsLink.lean`): application data goes through
LeanTLS's `Conn.write`/`read`, and closing sends `close_notify` (`Conn.close`) before the socket is
shut down (R73). -/
def tlsLink (t : LeanTLS.Server.Conn) (w : Watch) : Shell.Link Async :=
  tlsLinkOf t (try w.sock.shutdown catch _ => pure ()) (fun n => w.limit.set n)

/-! ## Files -/

/-- Files up to this size are kept in the small-file cache, up to `cacheMaxBytes` in all. -/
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

/-- An upstream connection: registered with the watchdog until it is closed (`Shell.proxyOn`
closes it on every path). -/
def connectLink (env : Env) (up : Upstream) : Async (Shell.Link Async) := do
  let sock ← connectUpstream up
  let (w, id) ← watch env sock
  let l := tcpLink w
  return { l with close := do (try l.close catch _ => pure ()); unwatch env id }

/-! ## The effects, for `Shell` -/

/-- The real effects: clocks, `stat` (`statPath`), the file cache, the logs, upstream
connections. `Shell`'s loops run over these. -/
def ioOps (env : Env) : Shell.Ops Async where
  monoMs := (IO.monoMsNow : BaseIO Nat)
  nowSecs := (nowSecs : IO Int)
  dateCache := (env.dateCache.get : BaseIO _)
  setDateCache p := (env.dateCache.set p : BaseIO _)
  stat p := (statPath env.caseless p : IO _)
  listDir p := (listDir p : IO _)
  readWhole p s mt := (readFileCached env p s mt : IO _)
  gzipFile p s mt l := (gzipCached env p s mt l : IO _)
  openFile p := do
    let h ← (IO.FS.Handle.mk p .read : IO _)
    return { read := fun n => (h.read n.toUSize : IO _) }
  logLine line := match env.log with
    | none => pure ()
    | some m => (m.atomically do
        let h ← get
        h.write (Shell.bytesOf line)
        h.flush : IO _)
  warn s := (eprintln s : IO _)
  connect up := connectLink env up
  boundarySeq := (env.boundarySeq.get : BaseIO _)
  setBoundarySeq k := (env.boundarySeq.set k : BaseIO _)
  limit call := (env.limiter.atomically (modifyGet (limTrans env.cfg.http.reqZones env.cfg.http.connZones call)) : BaseIO _)
  sleep ms := Std.Async.sleep (.ofNat ms)

/-- The TLS identity for an SNI name on a connection to local address `la` and `port`
(`pickIdentityAt`, R76): among the servers of that address only (`localServers` of the whole
configuration), `certServer`'s, else the first there that has one. -/
def pickIdentity (env : Env) (la : ClientAddr) (port : Nat) (sni : Option String) :
    Option LeanTLS.Server.Identity :=
  pickIdentityAt (fun i => (env.idents[i]?).join) env.http.servers la port (sni.map ofStr)

/-- One accepted connection: register it with the watchdog, restrict the configuration to its
local address (`Config.atLocal`, R24), and run `Shell.serveConn` over it. -/
def serveConn (env : Env) (port : Nat) (ssl : Bool) (c : TCP.Socket.Client) : Async Unit :=
  withWatch env c fun w => do
  -- only the servers of the local address the client connected to (`Config.atLocal`, R24)
  let la ← try (clientOf <$> c.getSockName) catch _ => pure .unknown
  -- the certificate: chosen among the servers of `la` by `pickIdentityAt` itself (R76)
  let pick := pickIdentity env la port
  let env := { env with cfg := env.cfg.atLocal la port }
  let sa ← try (some <$> c.getPeerName) catch _ => pure none
  -- the TCP peer: behind a load balancer this is the balancer (no `set_real_ip_from`)
  let cx : Shell.Ctx := { http := env.http, users := env.users, via := env.via, port,
                          peer := (sa.map addrString).getD "-", client := (sa.map clientOf).getD .unknown,
                          logging := env.log.isSome, fuel := Shell.bigFuel }
  let tr : LeanTLS.Server.Transport := { recv := recvW w, send := sendW w }
  let accept : Async (Shell.Accepted Async) := do
    -- the whole handshake within 60 s, however slowly its records arrive
    w.limit.set ((← IO.monoMsNow) + clientHeaderTimeoutMs)
    match ← LeanTLS.Server.accept tr pick clientHeaderTimeoutMs with
    | .tls t => w.limit.set 0; return .tls (tlsLink t w)
    | .plain _ => return .plain
    | .failed _ => return .failed
  Shell.serveConn (ioOps env) cx ssl (tcpLink w) accept

/-! ## Listeners and main -/

/-- `bind` with SO_REUSEPORT, so every worker process can listen on the same port (Linux; elsewhere
libuv reports "operation not supported"). Implemented in `SRC/NATIVE/reuseport.c` until Lean's `Std.Async`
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
    sv.s.root.toList ++ sv.locations.flatMap fun l => l.s.root.toList ++ l.alias.toList).map
      dropTrailingSlash
  let mut caseless := []
  for d in dirs.eraseDups do
    if ← caselessDir d then caseless := d :: caseless
  unless caseless.isEmpty || quiet do
    IO.eprintln s!"  case-insensitive file system under {caseless.map toStr}: file names must match exactly"
  -- the limiter's hashing seed (which list of a zone a client lands in), random per start
  let limitSeed := (← IO.getRandomBytes 8).foldl (fun n b => n * 256 + b.toNat) 0
  let env : Env := { cfg, log, idents, users, caseless, watches := ← Std.Mutex.new {}, active := ← IO.mkRef 0, nextId := ← IO.mkRef 0,
                     dateCache := ← IO.mkRef (0, httpDate 0), fileCache := ← Std.Mutex.new {},
                     boundarySeq := ← IO.mkRef 1, via := ofStr via,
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
