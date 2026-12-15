import LeanNginx.Http
import LeanNginx.Regex
import LeanNginx.RegexCap
import LeanNginx.Access
import LeanNginx.Limit
/-!
# nginx configuration files

Three layers, all pure:

1. `lex`: bytes → tokens (words, quoted strings, `;`, `{`, `}`; `#` comments).
2. `parseDirectives`: tokens → a tree of `Directive`s (nginx's generic block syntax).
3. `elabConfig`: the tree → a typed `Config` (`http`, `server`, `location` …), with nginx's
   error messages for unknown or misplaced directives and bad arguments.

`include` is expanded by the IO layer between 2 and 3. Directives that only tune nginx's
internals (`sendfile`, `ssl_protocols`, …) are accepted with no effect so that stock
configuration files load (`silentDirectives`; those in `ignoredDirectives` with a warning).
Every other directive is either implemented and allowed where it appears, or refused: nothing is
silently dropped. `LeanNginx/SpecConfig.lean` proves this, and that the elaborated `auth_basic`
of every location is the one its text sets.
-/
namespace LeanNginx

/-! ## Lexer -/

inductive Tok where
  | word (b : Bytes)
  | semi
  | lbrace
  | rbrace
  deriving Repr, DecidableEq, Inhabited

def isSpaceB (c : UInt8) : Bool := c == 32 || c == 9 || c == 10 || c == 13

def wordEnd (c : UInt8) : Bool := isSpaceB c || c == 59 || c == 123 || c == 125

/-- Unquoted word: up to whitespace, `;`, `{`, `}`. -/
def takeWord : Bytes → Bytes × Bytes
  | [] => ([], [])
  | c :: rest =>
    if wordEnd c then ([], c :: rest)
    else let (w, r) := takeWord rest; (c :: w, r)

/-- What a backslash followed by `c` stands for inside a quoted string, as in nginx's
`ngx_conf_read_token`: `\"`, `\'` and `\\` are the byte itself, `\n`, `\t`, `\r` are control
bytes, and any other escape is kept as written, backslash included (so a regex such as
`"^/admin/\d+"` reaches the regex compiler unchanged). -/
def unescape (c : UInt8) : Bytes :=
  if c == 34 || c == 39 || c == 92 then [c]
  else if c == 110 then [10] else if c == 116 then [9] else if c == 114 then [13]
  else [92, c]

/-- Quoted string body after the opening quote `q`; a backslash escapes the next byte
(see `unescape`). -/
def takeQuoted (q : UInt8) : Bytes → Option (Bytes × Bytes)
  | [] => none
  | 92 :: c :: rest => do
    let (w, r) ← takeQuoted q rest
    pure (unescape c ++ w, r)
  | c :: rest =>
    if c == q then some ([], rest)
    else do let (w, r) ← takeQuoted q rest; pure (c :: w, r)

def skipLine : Bytes → Bytes
  | [] => []
  | c :: rest => if c == 10 then rest else skipLine rest

def lexAux : Nat → Bytes → Except String (List Tok)
  | 0, _ => .error "configuration too large"
  | _, [] => .ok []
  | fuel + 1, c :: rest =>
    if isSpaceB c then lexAux fuel rest
    else if c == 35 then lexAux fuel (skipLine rest)
    else if c == 59 then (Tok.semi :: ·) <$> lexAux fuel rest
    else if c == 123 then (Tok.lbrace :: ·) <$> lexAux fuel rest
    else if c == 125 then (Tok.rbrace :: ·) <$> lexAux fuel rest
    else if c == 34 || c == 39 then
      match takeQuoted c rest with
      | none => .error "unexpected end of file, expecting closing quote"
      | some (w, r) => (Tok.word w :: ·) <$> lexAux fuel r
    else
      let (w, r) := takeWord (c :: rest)
      (Tok.word w :: ·) <$> lexAux fuel r

def lex (b : Bytes) : Except String (List Tok) := lexAux (b.length + 1) b

/-! ## Directive trees -/

inductive Directive where
  | mk (name : Bytes) (args : List Bytes) (block : Option (List Directive))
  deriving Repr, Inhabited

def Directive.name : Directive → Bytes | .mk n _ _ => n
def Directive.args : Directive → List Bytes | .mk _ a _ => a
def Directive.block : Directive → Option (List Directive) | .mk _ _ b => b

def takeArgs : List Tok → List Bytes × List Tok
  | .word w :: rest => let (a, r) := takeArgs rest; (w :: a, r)
  | toks => ([], toks)

/-- Parse a sequence of directives up to `}` (or end of input when `top`). -/
def parseBlock : Nat → Bool → List Tok → Except String (List Directive × List Tok)
  | 0, _, _ => .error "configuration nested too deeply"
  | _, top, [] => if top then .ok ([], []) else .error "unexpected end of file, expecting \"}\""
  | fuel + 1, top, t :: rest =>
    match t with
    | .rbrace => if top then .error "unexpected \"}\"" else .ok ([], rest)
    | .semi => .error "unexpected \";\""
    | .lbrace => .error "unexpected \"{\""
    | .word n =>
      let (args, rest') := takeArgs rest
      match rest' with
      | .semi :: r => do
        let (ds, r') ← parseBlock fuel top r
        pure (.mk n args none :: ds, r')
      | .lbrace :: r => do
        let (inner, r1) ← parseBlock fuel false r
        let (ds, r2) ← parseBlock fuel top r1
        pure (.mk n args (some inner) :: ds, r2)
      | _ => .error s!"directive \"{toStr n}\" is not terminated by \";\""

def parseDirectives (b : Bytes) : Except String (List Directive) := do
  let toks ← lex b
  let (ds, _) ← parseBlock (toks.length + 1) true toks
  pure ds

/-! ## `include` file patterns

`include` is expanded by the IO layer (`Main.expandIncludes`) with these pure functions. nginx
expands a pattern with glob(3); leannginx expands `*` in the file name exactly as glob does
(`globMatch_iff` in `SpecConfig.lean`) and refuses every pattern it would not expand exactly
(`includePatternOk`), and an `include` with a block, instead of reading fewer files or dropping
the block. -/

/-- glob(3)'s match of one file name: `*` matches any run of bytes (including none), every other
byte matches itself. -/
def globMatch : Bytes → Bytes → Bool
  | [], n => n.isEmpty
  | 42 :: p, n => (List.range (n.length + 1)).any fun i => globMatch p (n.drop i)
  | c :: p, d :: n => c == d && globMatch p n
  | _ :: _, [] => false

/-- The file names the last component `pat` of an `include` pattern names: `globMatch`, and as in
glob(3) without `GLOB_PERIOD`, a name starting with `.` only for a pattern starting with `.`. -/
def includeMatch (pat name : Bytes) : Bool :=
  (name.head? != some 46 || pat.head? == some 46) && globMatch pat name

/-- An `include` pattern leannginx expands exactly as nginx does: none of glob's other special
bytes (`?`, `[`, `\`), and `*` only in the last path component (the file name). -/
def includePatternOk (pat : Bytes) : Bool :=
  !pat.any (fun c => c == 63 || c == 91 || c == 92) &&
  !(pat.reverse.dropWhile (· != 47)).contains 42

/-! ## Typed configuration -/

inductive LocKind where
  /-- `location = /uri` -/
  | exact
  /-- `location ^~ /uri` (no regex locations exist here, so it behaves like a prefix) -/
  | noRegex
  /-- `location /uri` -/
  | pre
  /-- `location ~ regex` / `location ~* regex` (case-insensitivity is compiled into `re`) -/
  | regex (re : Re)
  deriving Repr, DecidableEq, Inhabited

structure Upstream where
  host : String
  port : Nat
  /-- `proxy_pass http://h:p/uri` replaces the matched location prefix with `uri`. -/
  uri : Option Bytes
  /-- In a regex location, `proxy_pass http://h:p/uri$1…`: `uri` is the text before the first
  regex capture, `capTail` the rest, expanded with the captures (`$1` … `$9`). -/
  capTail : Option Bytes := none
  deriving Repr, Inhabited, DecidableEq

/-- Settings inherited http → server → location (a lower level overrides, as in nginx). -/
structure Settings where
  root : Option Bytes := none
  index : Option (List Bytes) := none
  autoindex : Option Bool := none
  addHeaders : Option (List (Bytes × Bytes)) := none
  errorPages : Option (List (Nat × Bytes)) := none
  defaultType : Option Bytes := none
  maxBody : Option Nat := none
  sslCert : Option Bytes := none
  sslKey : Option Bytes := none
  gzip : Option Bool := none
  /-- `gzip_types` (lower case); `text/html` is always included, `*` means every type. -/
  gzipTypes : Option (List Bytes) := none
  gzipMinLength : Option Nat := none
  gzipLevel : Option Nat := none
  gzipVary : Option Bool := none
  /-- `auth_basic`: `some (some realm)` = on, `some none` = `off`. -/
  authBasic : Option (Option Bytes) := none
  /-- `auth_basic_user_file`, relative to the configuration directory. -/
  authUserFile : Option Bytes := none
  /-- `allow`/`deny` rules of this level, in text order; `none` when the level has none (it then
  inherits the enclosing level's list, else it replaces it entirely, as in nginx). -/
  access : Option (List AccessRule) := none
  /-- `proxy_set_header name value` entries of this level, in text order (values unexpanded). As in
  nginx, a level with any `proxy_set_header` replaces the outer level's list entirely. -/
  proxyHeaders : Option (List (Bytes × Bytes)) := none
  /-- `limit_req` lines of this level, in text order; `none` when the level has none (it then
  inherits the enclosing level's list, else it replaces it, as in nginx). -/
  limitReqs : Option (List LimitReq) := none
  /-- `limit_req_status` (nginx's default 503). -/
  limitReqStatus : Option Nat := none
  /-- `limit_conn` lines of this level, inherited like `limitReqs`. -/
  limitConns : Option (List LimitConn) := none
  /-- `limit_conn_status` (nginx's default 503). -/
  limitConnStatus : Option Nat := none
  deriving Repr, Inhabited, DecidableEq

def Settings.merge (child parent : Settings) : Settings where
  root := child.root <|> parent.root
  index := child.index <|> parent.index
  autoindex := child.autoindex <|> parent.autoindex
  addHeaders := child.addHeaders <|> parent.addHeaders
  errorPages := child.errorPages <|> parent.errorPages
  defaultType := child.defaultType <|> parent.defaultType
  maxBody := child.maxBody <|> parent.maxBody
  sslCert := child.sslCert <|> parent.sslCert
  sslKey := child.sslKey <|> parent.sslKey
  gzip := child.gzip <|> parent.gzip
  gzipTypes := child.gzipTypes <|> parent.gzipTypes
  gzipMinLength := child.gzipMinLength <|> parent.gzipMinLength
  gzipLevel := child.gzipLevel <|> parent.gzipLevel
  gzipVary := child.gzipVary <|> parent.gzipVary
  authBasic := child.authBasic <|> parent.authBasic
  authUserFile := child.authUserFile <|> parent.authUserFile
  access := child.access <|> parent.access
  proxyHeaders := child.proxyHeaders <|> parent.proxyHeaders
  limitReqs := child.limitReqs <|> parent.limitReqs
  limitReqStatus := child.limitReqStatus <|> parent.limitReqStatus
  limitConns := child.limitConns <|> parent.limitConns
  limitConnStatus := child.limitConnStatus <|> parent.limitConnStatus

structure Location where
  kind : LocKind
  uri : Bytes
  s : Settings := {}
  alias : Option Bytes := none
  ret : Option (Nat × Option Bytes) := none
  tryFiles : Option (List Bytes) := none
  proxy : Option Upstream := none
  deriving Repr, Inhabited, DecidableEq

structure Listen where
  /-- `none` = all addresses. -/
  addr : Option String
  port : Nat
  default : Bool
  /-- `listen … ssl`: TLS 1.3 on this socket. -/
  ssl : Bool := false
  deriving Repr, Inhabited, DecidableEq

structure Server where
  /-- Position in the `http` block (identifies the server's TLS certificate). -/
  idx : Nat := 0
  listens : List Listen := []
  names : List Bytes := []
  s : Settings := {}
  ret : Option (Nat × Option Bytes) := none
  locations : List Location := []
  deriving Repr, Inhabited

structure HttpConf where
  s : Settings := {}
  servers : List Server := []
  /-- extension (lower case) → MIME type -/
  types : List (Bytes × Bytes) := []
  /-- `none` = `access_log off` -/
  accessLog : Option Bytes := some b!"logs/access.log"
  keepaliveTimeout : Nat := 75
  serverTokens : Bool := true
  /-- `limit_req_zone`s, in text order. -/
  reqZones : List ReqZone := []
  /-- `limit_conn_zone`s, in text order. -/
  connZones : List ConnZone := []
  deriving Repr, Inhabited

structure Config where
  http : HttpConf := {}
  errorLog : Option Bytes := none
  /-- `worker_processes`: `some n` processes, `none` = `auto` (one per CPU core). -/
  workers : Option Nat := some 1
  /-- `worker_connections` (in `events`): open client connections at most, per process. Further
  connections are closed at once (nginx: "worker_connections are not enough"). -/
  workerConnections : Nat := 512
  deriving Repr, Inhabited

/-! ### Argument parsers -/

def onOff (name : Bytes) : List Bytes → Except String Bool
  | [v] => if v == b!"on" then .ok true else if v == b!"off" then .ok false
           else .error s!"invalid value \"{toStr v}\" in \"{toStr name}\" directive, it must be \"on\" or \"off\""
  | _ => .error s!"invalid number of arguments in \"{toStr name}\" directive"

/-- `10`, `10k`, `10m`, `1g` (bytes). -/
def parseSize (b : Bytes) : Option Nat :=
  match b.getLast? with
  | some c =>
    let c := toLower c
    let mul := if c == 107 then 1024 else if c == 109 then 1024 * 1024
               else if c == 103 then 1024 * 1024 * 1024 else 1
    let digits := if mul == 1 then b else b.dropLast
    (· * mul) <$> parseNat? digits
  | none => none

/-- `75`, `75s`, `2m`, `1h` (seconds). -/
def parseTime (b : Bytes) : Option Nat :=
  match b.getLast? with
  | some c =>
    let mul := if c == 115 then 1 else if c == 109 then 60 else if c == 104 then 3600 else 0
    if mul == 0 then parseNat? b else (· * mul) <$> parseNat? b.dropLast
  | none => none

/-- `8080`, `127.0.0.1:8080`, `*:8080`, `localhost:8080`, `[::]:8080`, plus `default_server`.
`*` and `0.0.0.0` mean every IPv4 address (stored as `none`, like a bare port); any other
address must be an IPv4 or IPv6 address. -/
def parseListen (args : List Bytes) : Except String Listen := do
  match args with
  | [] => throw "invalid number of arguments in \"listen\" directive"
  | a :: opts =>
    for o in opts do
      if o == b!"default_server" || o == b!"default" || o == b!"reuseport" || o == b!"ssl" ||
         o == b!"http2" then pure ()
      else if o == b!"quic" then
        throw "\"quic\" in \"listen\" is not supported by leannginx (HTTP/1.1 over TCP only)"
      else throw s!"invalid parameter \"{toStr o}\""
    let dflt := opts.contains b!"default_server" || opts.contains b!"default"
    let (addr, portB) :=
      if a.head? == some 91 then
        let (v6, rest) := splitFirst 93 (a.drop 1)
        (some v6, match rest with | some (58 :: p) => p | _ => b!"80")
      else match splitFirst 58 a with
        | (p, none) => if p.all isDigit then (none, p) else (some p, b!"80")
        | (h, some p) => (some h, p)
    let some port := parseNat? portB | throw s!"invalid port in \"{toStr a}\" of the \"listen\" directive"
    unless 0 < port && port < 65536 do throw s!"invalid port in \"{toStr a}\" of the \"listen\" directive"
    let addrB : Option Bytes := match addr with
      | some h => if h == b!"*" || h == b!"0.0.0.0" then none
                  else if h == b!"localhost" then some b!"127.0.0.1" else some h
      | none => none
    -- The address must be one the server can match a connection's local address against
    -- (`listenAddr`): an IPv4 or IPv6 address. nginx would resolve a host name here; leannginx
    -- cannot bind one either, so it is refused now rather than when binding.
    let addr := addrB.map toStr
    if let some hb := addrB then
      unless (parseV4 hb).isSome || (parseV6 hb).isSome do
        throw s!"host not found in \"{toStr a}\" of the \"listen\" directive (only IPv4/IPv6 addresses, \"*\" and \"localhost\" are supported)"
    pure { addr, port, default := dflt, ssl := opts.contains b!"ssl" }

/-- A regex capture reference starts here: `$` and a digit `1`…`9` (nginx's `$1` … `$9`). -/
def capRefAt : Bytes → Bool
  | 36 :: d :: _ => 49 ≤ d && d ≤ 57
  | _ => false

/-- The URI part of `proxy_pass` split before its first regex capture. -/
def capSplit : Bytes → Bytes × Bytes
  | [] => ([], [])
  | c :: rest =>
    if capRefAt (c :: rest) then ([], c :: rest)
    else let (a, b) := capSplit rest; (c :: a, b)

/-- `proxy_pass http://host[:port][/uri]`; in a regex location the URI may use the captures
(`http://host/x/$1`, `capTail`). -/
def parseUpstream (u : Bytes) : Except String Upstream := do
  unless isPrefixB b!"http://" (lowerB u) do
    if isPrefixB b!"https://" (lowerB u) then throw "proxy_pass to https:// is not supported (yet)"
    throw s!"invalid URL prefix in \"{toStr u}\""
  let rest := u.drop 7
  let (auth, path?) := splitFirst 47 rest
  let (h, p?) :=
    if auth.head? == some 91 then
      let (v6, r) := splitFirst 93 (auth.drop 1)
      (v6, match r with | some (58 :: p) => some p | _ => none)
    else splitFirst 58 auth
  if h.isEmpty then throw s!"no host in \"{toStr u}\" of the \"proxy_pass\" directive"
  let port ← match p? with
    | none => pure 80
    | some p => match parseNat? p with
      | some n => if 0 < n && n < 65536 then pure n else throw s!"invalid port in upstream \"{toStr u}\""
      | none => throw s!"invalid port in upstream \"{toStr u}\""
  pure { host := toStr h, port, uri := (fun p => 47 :: p) <$> path? }

/-- `proxy_pass` in a location (`isRegex`: a regex location): a URI part that uses regex captures
(`http://h/x/$1`) is split before its first capture (`capTail`, expanded per request), and is
only allowed in a regex location; in a regex location a URI part without captures is refused, as
by nginx; a variable in the host is refused. -/
def upCaps (isRegex : Bool) (a : Bytes) (up : Upstream) : Except String Upstream :=
  if (splitFirst 47 (a.drop 7)).1.contains 36 then .error "variables in the host of \"proxy_pass\" are not supported by leannginx"
  else
    match up.uri with
    | some p =>
      match capSplit p with
      | (_, []) =>
        if isRegex then
          .error "\"proxy_pass\" cannot have a URI part in a location given by a regular expression (unless it uses captures)"
        else .ok up
      | (pre, tail) =>
        if isRegex then .ok { up with uri := some pre, capTail := some tail }
        else .error "regex captures in \"proxy_pass\" need a regex location"
    | none => .ok up

/-- Header names a configuration may not add: the server alone frames a response
(`Content-Length`, `Transfer-Encoding`) and decides the connection's fate (`Connection`), and the
other connection-specific fields of RFC 9110 §7.6.1 (`Keep-Alive`, `TE`, `Upgrade`,
`Proxy-Connection`) would have to be listed in a `Connection` field the server does not write. -/
def framingHeaders : List Bytes :=
  [b!"content-length", b!"transfer-encoding", b!"connection", b!"keep-alive", b!"te", b!"upgrade",
   b!"proxy-connection"]

/-- A `server_name` we can match: no `*` except as a leading `*.` (nginx also has trailing
wildcards, `www.example.*`, which leannginx does not implement and therefore refuses). -/
def serverNameOk (n : Bytes) : Bool :=
  if n.take 2 == b!"*." then !(n.drop 2).contains 42 else !n.contains 42

/-- `error_page` codes: nginx's 300..599, without 304 (a 304 has no body to show a page in). -/
def errorPageCodeOk (k : Nat) : Bool := 300 ≤ k && k ≤ 599 && k != 304

/-- `return` codes: a final status (200..599) or nginx's 444 (close without answering). 1xx would
be read as an interim response and leave the client waiting; below 100 is not a status code.
401 is refused (nginx accepts it): a 401 must carry a `WWW-Authenticate` challenge (RFC 9110
§11.6.1), which only `auth_basic` gives. -/
def returnCodeOk (c : Nat) : Bool := ((200 ≤ c && c ≤ 599) && c != 401) || c == 444

def parseReturn (args : List Bytes) : Except String (Nat × Option Bytes) :=
  match args with
  | [a] =>
    match parseNat? a with
    | some c => if returnCodeOk c then .ok (c, none) else .error "invalid return code"
    | none =>
      if isPrefixB b!"http://" a || isPrefixB b!"https://" a || isPrefixB b!"$scheme" a then .ok (302, some a)
      else .error s!"invalid return code \"{toStr a}\""
  | [a, t] =>
    match parseNat? a with
    | some c => if returnCodeOk c then .ok (c, some t) else .error "invalid return code"
    | none => .error s!"invalid return code \"{toStr a}\""
  | _ => .error "invalid number of arguments in \"return\" directive"

/-! ### Elaboration

Every level (`main`, `events`, `http`, `server`, `location`) is a fold of a *step* over the
block's directives (`foldBody`). Each step first classifies the directive (`classify`): a
directive leannginx implements (`Known`) and that is allowed in this block, a tuning knob with no
effect (`silentDirectives`, `ignoredDirectives`), or an error (refused for security, misplaced,
unknown). Nothing else is accepted, so a successful elaboration has looked at every directive.

Single-valued directives (`root`, `alias`, `auth_basic`, `proxy_pass`, `try_files`, …) may be
given once per block, like in nginx ("is duplicate"); `index`, `add_header`, `error_page`,
`allow`/`deny`, `listen` and `server_name` accumulate; of several `return`s the first one wins (nginx's rewrite
phase stops at the first). Two `location`s with the same URI and kind (`=`, or prefix/`^~`) are
refused ("duplicate location"). -/

/-- Tuning knobs of nginx's process model and buffers: accepted silently, no effect. None of
them changes what a client is answered, which connections are accepted or how long they live
(those are in `ignoredDirectives`, with a warning). -/
def silentDirectives : List Bytes :=
  [b!"pid", b!"sendfile", b!"tcp_nopush",
   b!"tcp_nodelay", b!"types_hash_max_size", b!"types_hash_bucket_size",
   b!"server_names_hash_bucket_size", b!"server_names_hash_max_size",
   b!"worker_rlimit_nofile", b!"client_body_buffer_size",
   b!"reset_timedout_connection", b!"open_file_cache", b!"ssl_buffer_size"]

/-- Accepted for compatibility but with no effect: warned about (`ignoredWarning`). Among them
the limits leannginx does not take from the configuration (its built-in ones apply: 60 s for
every read and write, `Watch.limit`, no limit on requests per connection) and the TLS knobs (the
TLS stack has its own fixed protocol version and cipher suites, LeanTLS). -/
def ignoredDirectives : List Bytes :=
  [b!"log_format", b!"gzip_proxied", b!"gzip_http_version", b!"gzip_buffers",
   b!"gzip_disable", b!"gzip_static", b!"charset", b!"proxy_redirect", b!"etag",
   b!"if_modified_since", b!"expires",
   -- redirects are always relative (issue #8), as with `absolute_redirect off`, so neither
   -- directive can make a redirect carry the client's `Host`
   b!"absolute_redirect", b!"server_name_in_redirect", b!"port_in_redirect",
   -- limits and timeouts: the built-in ones apply
   b!"keepalive_requests", b!"client_header_timeout", b!"client_body_timeout", b!"send_timeout",
   b!"proxy_read_timeout", b!"proxy_connect_timeout", b!"proxy_send_timeout",
   b!"proxy_http_version", b!"proxy_buffering",
   -- TLS: LeanTLS's own protocol version and cipher suites apply
   b!"ssl_protocols", b!"ssl_ciphers", b!"ssl_prefer_server_ciphers", b!"ssl_session_cache",
   b!"ssl_session_timeout", b!"ssl_session_tickets", b!"ssl_stapling", b!"ssl_stapling_verify",
   b!"ssl_trusted_certificate", b!"ssl_dhparam", b!"ssl_ecdh_curve", b!"ssl_early_data",
   b!"http2"]

/-- Unsupported directives whose *silent* acceptance would turn off a protection the operator
asked for. These fail `nginx -t` with an explanation, so the operator is never left trusting a
defence that is not in effect (a stock nginx honours each of these). -/
def securityRejected : List (Bytes × String) :=
  [(b!"user",
      "leannginx does not drop privileges, so running it as root to bind ports 80/443 would stay root. Run it as a non-root user instead.")]

/-! ### Variables in arguments

`return` texts and `try_files` entries are expanded with the request's variables (`Vars.lookup`
in `Route.lean`: `routeVarKnown` names exactly the variables it knows, `lookup_isSome_iff`). Every
other directive uses its arguments as written. `nginx -t` refuses a variable leannginx does not
implement (`$1`, `$foo`, …) and any variable in a directive that is not expanded (`alias`,
`root`, `index`, `error_page`, `add_header`, `proxy_pass`, …), instead of sending it as text
(`argsError`, checked by `classify` for every directive). -/

def isVarByte (c : UInt8) : Bool := isAlpha c || isDigit c || c == 95

/-- A regex capture's name: one digit `1`…`9`. -/
def isCapName (n : Bytes) : Bool :=
  match n with
  | [d] => 49 ≤ d && d ≤ 57
  | _ => false

/-- The name after an unbraced `$`: one digit `1`…`9` (a regex capture: nginx reads `$12` as `$1`
and `2`), else the longest run of name bytes. -/
def capOr (rest : Bytes) : Bytes :=
  match rest with
  | d :: _ => if isCapName [d] then [d] else rest.takeWhile isVarByte
  | [] => []

/-- The variable names a value refers to (`$name`, `${name}`), in order (a braced digit `${1}`
as `{1`, which no directive knows). -/
def varRefs : Nat → Bytes → List Bytes
  | 0, _ => []
  | _, [] => []
  | fuel + 1, 36 :: 123 :: rest =>
    let n := rest.takeWhile isVarByte
    -- `${1}` is not a capture in nginx but an (unknown) variable named `1`: kept as `{1`.
    (if isCapName n then 123 :: n else n) :: varRefs fuel (rest.drop n.length)
  | fuel + 1, 36 :: rest =>
    let n := capOr rest
    (if n.isEmpty then [] else [n]) ++ varRefs fuel (rest.drop n.length)
  | fuel + 1, _ :: rest => varRefs fuel rest

/-- The variable names of all of a directive's arguments. -/
def argRefs (args : List Bytes) : List Bytes := args.flatMap fun a => varRefs (a.length + 1) a

/-- The variables routing expands by name. -/
def routeVarNames : List Bytes :=
  [b!"uri", b!"document_uri", b!"request_uri", b!"args", b!"query_string", b!"is_args", b!"host",
   b!"server_name", b!"request_method", b!"remote_addr", b!"server_port", b!"scheme"]

/-- The variable families routing expands: `$arg_NAME` (a query argument), `$http_NAME` (request
fields), `$cookie_NAME` (a cookie). The name after the prefix must not be empty. -/
def varPrefixes : List Bytes := [b!"arg_", b!"http_", b!"cookie_"]

/-- A variable routing knows (`Vars.lookup` gives a value for it, for every request). -/
def routeVarKnown (n : Bytes) : Bool :=
  routeVarNames.contains n || isCapName n || varPrefixes.any fun p => isPrefixB p n && p.length < n.length

/-- The request field `$http_<name>` reads: `_` as `-`, lower case. -/
def httpVarField (n : Bytes) : Bytes := lowerB (n.map fun c => if c == 95 then 45 else c)

/-- nginx's `$arg_NAME`: the value of the first `NAME=value` argument of the query (`&`-separated,
the name compared case-insensitively, the value as sent, not decoded). -/
def argValue (args name : Bytes) : Option Bytes :=
  (splitOnByte 38 args).findSome? fun kv =>
    match splitFirst 61 kv with
    | (k, some val) => if lowerB k == lowerB name then some val else none
    | _ => none

/-- nginx's `$cookie_NAME`: the value of the first cookie `NAME=value` of the request's `Cookie`
fields (`;`-separated, trimmed, the name compared case-insensitively). -/
def cookieValue (hs : List (Bytes × Bytes)) (name : Bytes) : Option Bytes :=
  ((headerVals hs b!"cookie").flatMap (splitOnByte 59)).findSome? fun kv =>
    match splitFirst 61 (trimWS kv) with
    | (k, some val) => if lowerB k == lowerB name then some val else none
    | _ => none

/-! ### Redirect texts with a host

A `return` redirect text that writes `scheme://` (a scheme, or `$scheme`) names a host: the
authority text after `//` (`authText`) is an optional leading variable (`$host`) and then the
bytes before the first `/ \ ? #` or `$`. `Route.redirectTarget` keeps that authority apart from
what follows, so a variable after it (`https://example.com$args`) can never change the host, and
`nginx -t` refuses texts whose host would come from the request or be empty
(`redirectTextError`). -/

/-- Bytes a `Location` carries as they are: printable ASCII except space, and bytes from 128 up
(every other byte is percent-encoded, `Route.locEncode`). -/
def locByteOk (c : UInt8) : Bool := 32 < c && c != 127

/-- A byte that ends a URL's authority for a browser: `/`, `\`, `?`, `#`. -/
def authEndB (c : UInt8) : Bool := c == 47 || c == 92 || c == 63 || c == 35

/-- A byte of a URI scheme after its first letter (RFC 3986 §3.1). -/
def schemeByte (c : UInt8) : Bool := isAlpha c || isDigit c || c == 43 || c == 45 || c == 46

/-- `scheme:` at the start of `b` (a letter, then letters, digits, `+`, `-`, `.`): the scheme and
what follows the colon. -/
def splitScheme (b : Bytes) : Option (Bytes × Bytes) :=
  if (b.head?.map isAlpha) == some true && (b.dropWhile schemeByte).head? == some 58 then
    some (b.takeWhile schemeByte, (b.dropWhile schemeByte).drop 1)
  else none

/-- `scheme://` at the start of a redirect text: `some s` for a written scheme `s`, `none` for
`$scheme://` or `${scheme}://`; and what follows the `//`. -/
def schemePrefix (t : Bytes) : Option (Option Bytes × Bytes) :=
  if isPrefixB b!"$scheme://" t then some (none, t.drop 10)
  else if isPrefixB b!"${scheme}://" t then some (none, t.drop 12)
  else match splitScheme t with
    | some (s, 47 :: 47 :: rest) => some (some s, rest)
    | _ => none

/-- A variable reference at the start of `b` (`$name` with a non-empty name, or `${name}`), and
the rest. -/
def leadingVar (b : Bytes) : Bytes × Bytes :=
  match b with
  | 36 :: 123 :: rest =>
    let n := rest.takeWhile isVarByte
    match rest.drop n.length with
    | 125 :: r => (36 :: 123 :: (n ++ [125]), r)
    | _ => ([], b)
  | 36 :: rest =>
    let n := rest.takeWhile isVarByte
    if n.isEmpty then ([], b) else (36 :: n, rest.drop n.length)
  | _ => ([], b)

/-- A byte of the written part of an authority: not `/ \ ? #` and not `$`. -/
def authLitByte (c : UInt8) : Bool := !authEndB c && c != 36

/-- `$server_port` written as the port of a host variable: `$host:$server_port`. -/
def portVarRefs : List Bytes := [b!"$server_port", b!"${server_port}"]

/-- The port variable that continues an authority `a` led by the host variable `v` (`a` ends with
`:`) at the start of `r`, if any. A written host never takes one (`redirectTextError` refuses a
variable after it). -/
def portAfterHost (v a r : Bytes) : Option Bytes :=
  if v.isEmpty then none
  else if a.getLast? != some 58 then none
  else portVarRefs.find? (isPrefixB · r)

/-- The authority text at the start of what follows `scheme://`: a leading variable reference, if
any, then the bytes up to the first `/ \ ? #` or `$`, and `$server_port` right after a `:` that
follows a host variable (`$host:$server_port`); and the rest. -/
def authText (b : Bytes) : Bytes × Bytes :=
  let a := (leadingVar b).1 ++ (leadingVar b).2.takeWhile authLitByte
  let r := (leadingVar b).2.dropWhile authLitByte
  match portAfterHost (leadingVar b).1 a r with
  | some p => (a ++ p, r.drop p.length)
  | none => (a, r)

/-- Host variables an authority may consist of: `$host` and `$server_name` (`${…}` too). -/
def hostVarRefs : List Bytes := [b!"$host", b!"${host}", b!"$server_name", b!"${server_name}"]

/-- Variables that may follow the authority directly: they always start a path. -/
def pathVarRefs : List Bytes :=
  [b!"$request_uri", b!"${request_uri}", b!"$uri", b!"${uri}", b!"$document_uri", b!"${document_uri}"]

/-- `nginx -t`'s check of a redirect text that writes `scheme://`: the authority is a host
variable (`$host`, `$server_name`) or written out, and then non-empty, without `@` (no userinfo,
RFC 9110 §4.2.4) and not starting with `:` (an empty host, §4.2.1); a variable right after it
must be one that starts a path (`$request_uri`, `$uri`). -/
def redirectTextError (t : Bytes) : Option String :=
  match schemePrefix t with
  | none => none
  | some (_, rest) =>
    let v := (leadingVar rest).1
    let lit := (leadingVar rest).2.takeWhile authLitByte
    let r := (authText rest).2
    if !v.isEmpty && !hostVarRefs.contains v then
      some s!"the host of redirect \"{toStr t}\" comes from \"{toStr v}\": only $host and $server_name may stand for the host"
    else if v.isEmpty && (lit.isEmpty || lit.head? == some 58) then
      some s!"redirect \"{toStr t}\" has an empty host (RFC 9110 §4.2.1)"
    else if !lit.all locByteOk then
      some s!"redirect \"{toStr t}\" has a space or a control byte in its host"
    else if lit.contains 64 then
      some s!"redirect \"{toStr t}\" carries userinfo (\"@\"), which RFC 9110 §4.2.4 forbids in a generated URI"
    else if r.head? == some 36 && !pathVarRefs.any (isPrefixB · r) then
      some s!"in redirect \"{toStr t}\" a variable follows the host directly and could change it: put \"/\" before it (only $request_uri and $uri may follow the host)"
    else none

/-- The redirect text of a `return` directive's arguments, if it has one: `return code URL` with
a redirect code, or `return URL`. -/
def returnRedirectText (args : List Bytes) : Option Bytes :=
  match args with
  | [a] => if (parseNat? a).isNone then some a else none
  | [c, t] => match parseNat? c with
    | some n => if [301, 302, 303, 307, 308].contains n then some t else none
    | none => none
  | _ => none

/-- Directives whose arguments are expanded with the request's variables. -/
def expandingDirectives : List Bytes := [b!"return", b!"try_files"]

/-- Directives whose arguments are used as written: a variable there would be sent or used as
text, so `nginx -t` refuses it. (`proxy_pass` takes regex captures only, `argsError`.) -/
def literalDirectives : List Bytes :=
  [b!"root", b!"alias", b!"index", b!"error_page", b!"add_header", b!"auth_basic",
   b!"auth_basic_user_file", b!"ssl_certificate", b!"ssl_certificate_key", b!"default_type"]

/-- `nginx -t`'s checks of a directive's arguments, before anything else: variables only where
they are expanded and only known ones (regex captures `$1`…`$9` are not implemented), an absolute
`index` file only as the directive's last name and only a path that normalises (nginx warns
that only the last index should be absolute), no `=code` in `error_page`, no regex
`server_name`, and a safe host in a redirect (`redirectTextError`). -/
def argsError (d : Directive) : Option String :=
  if expandingDirectives.contains d.name then
    match (argRefs d.args).find? (fun x => !routeVarKnown x) with
    | some x =>
      if x.head? == some 123 then
        some s!"unknown \"{toStr x.tail}\" variable in \"{toStr d.name}\" (regex captures are written $1 … $9)"
      else if !x.isEmpty && x.all isDigit then
        some s!"regex capture \"${toStr x}\" in \"{toStr d.name}\": only $1 … $9 are regex captures"
      else some s!"unknown \"{toStr x}\" variable in \"{toStr d.name}\" (or not supported by leannginx)"
    | none =>
      if d.name == b!"return" then (returnRedirectText d.args).bind redirectTextError else none
  else if literalDirectives.contains d.name then
    match (argRefs d.args).head? with
    | some x => some s!"variables are not supported in \"{toStr d.name}\" (\"${toStr x}\" would be used as written)"
    | none =>
      if d.name == b!"index" && (d.args.dropLast.any (·.head? == some 47) ||
          d.args.any (fun a => a.head? == some 47 && (normalizeDecoded a).isNone)) then
        some "only the last index in \"index\" directive may be absolute, and it must be a plain path"
      else if d.name == b!"error_page" && d.args.dropLast.any (·.head? == some 61) then
        some "\"=code\" responses in \"error_page\" are not supported by leannginx"
      else none
  else if d.name == b!"server_name" && d.args.any (·.head? == some 126) then
    some "regex server names (\"~…\") are not supported by leannginx"
  else if d.name == b!"proxy_pass" then
    match (argRefs d.args).find? (fun x => !isCapName x) with
    | some x => some s!"only regex captures ($1 … $9) are supported in \"proxy_pass\", not \"${toStr x}\""
    | none => none
  else none

/-- The block a directive appears in. -/
inductive Ctx where
  | main | events | http | server | location
  deriving Repr, DecidableEq, Inhabited

def Ctx.name : Ctx → String
  | .main => "main" | .events => "events" | .http => "http" | .server => "server"
  | .location => "location"

/-- The directives leannginx implements. -/
inductive Known where
  | root | index | autoindex | addHeader | errorPage | defaultType
  | gzip | gzipVary | gzipTypes | gzipMinLength | gzipCompLevel
  | authBasic | authBasicUserFile | allow | deny
  | sslCertificate | sslCertificateKey | clientMaxBodySize
  | proxySetHeader
  | limitReq | limitReqStatus | limitConn | limitConnStatus
  | alias | tryFiles | proxyPass
  | ret
  | listen | serverName | location
  | server | types | accessLog | keepaliveTimeout | serverTokens
  | http | events | workerProcesses
  | errorLog
  | workerConnections | use | multiAccept | acceptMutex | acceptMutexDelay | workerAioRequests
  | limitReqZone | limitConnZone
  deriving Repr, DecidableEq, Inhabited

def Known.name : Known → Bytes
  | .root => b!"root" | .index => b!"index" | .autoindex => b!"autoindex"
  | .addHeader => b!"add_header" | .errorPage => b!"error_page"
  | .defaultType => b!"default_type" | .gzip => b!"gzip" | .gzipVary => b!"gzip_vary"
  | .gzipTypes => b!"gzip_types" | .gzipMinLength => b!"gzip_min_length"
  | .gzipCompLevel => b!"gzip_comp_level" | .authBasic => b!"auth_basic"
  | .authBasicUserFile => b!"auth_basic_user_file" | .allow => b!"allow" | .deny => b!"deny"
  | .sslCertificate => b!"ssl_certificate"
  | .sslCertificateKey => b!"ssl_certificate_key"
  | .clientMaxBodySize => b!"client_max_body_size" | .proxySetHeader => b!"proxy_set_header"
  | .limitReq => b!"limit_req" | .limitReqStatus => b!"limit_req_status"
  | .limitConn => b!"limit_conn" | .limitConnStatus => b!"limit_conn_status"
  | .limitReqZone => b!"limit_req_zone" | .limitConnZone => b!"limit_conn_zone"
  | .alias => b!"alias"
  | .tryFiles => b!"try_files" | .proxyPass => b!"proxy_pass" | .ret => b!"return"
  | .listen => b!"listen" | .serverName => b!"server_name" | .location => b!"location"
  | .server => b!"server" | .types => b!"types" | .accessLog => b!"access_log"
  | .keepaliveTimeout => b!"keepalive_timeout" | .serverTokens => b!"server_tokens"
  | .http => b!"http" | .events => b!"events" | .workerProcesses => b!"worker_processes"
  | .errorLog => b!"error_log" | .workerConnections => b!"worker_connections"
  | .use => b!"use" | .multiAccept => b!"multi_accept" | .acceptMutex => b!"accept_mutex"
  | .acceptMutexDelay => b!"accept_mutex_delay"
  | .workerAioRequests => b!"worker_aio_requests"

def Known.all : List Known :=
  [.root, .index, .autoindex, .addHeader, .errorPage, .defaultType, .gzip, .gzipVary,
   .gzipTypes, .gzipMinLength, .gzipCompLevel, .authBasic, .authBasicUserFile, .allow, .deny,
   .sslCertificate, .sslCertificateKey, .clientMaxBodySize, .proxySetHeader, .alias, .tryFiles,
   .proxyPass,
   .ret, .listen, .serverName, .location, .server, .types, .accessLog, .keepaliveTimeout,
   .serverTokens, .http, .events, .workerProcesses, .errorLog, .workerConnections, .use,
   .multiAccept, .acceptMutex, .acceptMutexDelay, .workerAioRequests,
   .limitReq, .limitReqStatus, .limitConn, .limitConnStatus, .limitReqZone, .limitConnZone]

def Known.ofName (n : Bytes) : Option Known := Known.all.find? (·.name == n)

/-- Directives that set a field of `Settings` (handled by `elabSetting`). -/
def Known.isSetting : Known → Bool
  | .root | .index | .autoindex | .addHeader | .errorPage | .defaultType | .gzip | .gzipVary
  | .gzipTypes | .gzipMinLength | .gzipCompLevel | .authBasic | .authBasicUserFile
  | .allow | .deny
  | .sslCertificate | .sslCertificateKey | .clientMaxBodySize | .proxySetHeader
  | .limitReq | .limitReqStatus | .limitConn | .limitConnStatus => true
  | _ => false

/-- The blocks a directive may appear in. `client_max_body_size` is enforced only at `http`
level (the shell checks the request body against the `http` value), so it is refused below;
TLS certificates belong to servers, not locations. -/
def Known.ctxs : Known → List Ctx
  | .root | .index | .autoindex | .addHeader | .errorPage | .defaultType | .gzip | .gzipVary
  | .gzipTypes | .gzipMinLength | .gzipCompLevel | .authBasic | .authBasicUserFile
  | .allow | .deny | .proxySetHeader
  | .limitReq | .limitReqStatus | .limitConn | .limitConnStatus =>
    [.http, .server, .location]
  | .sslCertificate | .sslCertificateKey => [.http, .server]
  | .clientMaxBodySize => [.http]
  | .alias | .tryFiles | .proxyPass => [.location]
  | .ret => [.server, .location]
  | .listen | .serverName | .location => [.server]
  | .server | .types | .accessLog | .keepaliveTimeout | .serverTokens
  | .limitReqZone | .limitConnZone => [.http]
  | .http | .events | .workerProcesses => [.main]
  | .errorLog => [.main, .http, .server, .location]
  | .workerConnections | .use | .multiAccept | .acceptMutex | .acceptMutexDelay
  | .workerAioRequests => [.events]

def misplaced (k : Known) (ctx : Ctx) : String :=
  match k, ctx with
  | .clientMaxBodySize, _ =>
    s!"\"client_max_body_size\" is not allowed in {ctx.name}: leannginx enforces it only in the \"http\" block, so a value here would be accepted but not enforced. Set it in \"http\" (it then applies to every server)."
  | .location, .location => "nested locations are not supported by leannginx"
  | _, _ => s!"\"{toStr k.name}\" directive is not allowed here (in {ctx.name})"

/-- How directive `d` is treated in block `ctx`: `some k` = an implemented directive allowed
here, `none` = accepted with no effect; anything else is an error. -/
def classify (ctx : Ctx) (d : Directive) : Except String (Option Known) :=
  match securityRejected.lookup d.name with
  | some reason =>
    .error s!"directive \"{toStr d.name}\" is not supported and silently accepting it would disable a protection: {reason}"
  | none =>
    match argsError d with
    | some e => .error e
    | none =>
    match Known.ofName d.name with
    | some k => if k.ctxs.contains ctx then .ok (some k) else .error (misplaced k ctx)
    | none =>
      if ctx != .events && (silentDirectives.contains d.name || ignoredDirectives.contains d.name) then
        if d.block.isSome then .error s!"directive \"{toStr d.name}\" is not terminated by \";\""
        else .ok none
      else .error s!"unknown directive \"{toStr d.name}\" (or not allowed in {ctx.name})"

/-- A block's directives, one step each, left to right (`List.foldlM` for `Except`). -/
def foldBody {σ : Type} (step : σ → Directive → Except String σ) : σ → List Directive → Except String σ
  | s, [] => .ok s
  | s, d :: ds => match step s d with
    | .ok s' => foldBody step s' ds
    | .error e => .error e

def needArgs (d : Directive) (lo hi : Nat) : Except String Unit :=
  if lo ≤ d.args.length && d.args.length ≤ hi then .ok ()
  else .error s!"invalid number of arguments in \"{toStr d.name}\" directive"

def noBlock (d : Directive) : Except String Unit :=
  if d.block.isSome then .error s!"directive \"{toStr d.name}\" has no opening \"\{\"" else .ok ()

/-- The single argument of a directive without a block. -/
def oneArg (d : Directive) : Except String Bytes :=
  match d.args with
  | [a] => if d.block.isSome then .error s!"directive \"{toStr d.name}\" has no opening \"\{\"" else .ok a
  | _ => .error s!"invalid number of arguments in \"{toStr d.name}\" directive"

/-- A single-valued directive: an error if this block already set it (nginx: "is duplicate"). -/
def setOnce {α : Type} (d : Directive) (cur : Option α) (v : α) : Except String (Option α) :=
  if cur.isSome then .error s!"\"{toStr d.name}\" directive is duplicate" else .ok (some v)

/-- A path argument (`root`, `alias`) must not be empty. -/
def pathArg (d : Directive) : Except String Bytes := do
  let a ← oneArg d
  if a.isEmpty then throw s!"\"{toStr d.name}\" path must not be empty" else pure a

/-- `error_page` status codes. -/
def errorPageCodes : List Bytes → Except String (List Nat)
  | [] => .ok []
  | c :: cs =>
    match parseNat? c with
    | some k =>
      if errorPageCodeOk k then (k :: ·) <$> errorPageCodes cs
      else .error s!"value \"{toStr c}\" must be between 300 and 599 (and not 304, which has no body)"
    | none => .error s!"invalid value \"{toStr c}\" (\"=code\" responses are not supported)"

/-- The value an `auth_basic` argument sets: `off` turns authentication off. -/
def authArg (a : Bytes) : Option Bytes := if a == b!"off" then none else some a

/-- The argument of `allow`/`deny` (`all`, `unix:`, an address, `address/len`); anything else is
nginx's "invalid parameter". -/
def accessArg (d : Directive) : Except String AccessAddr := do
  let a ← oneArg d
  match parseAccessAddr a with
  | some (r, _) => pure r
  | none => throw s!"invalid parameter \"{toStr a}\" in \"{toStr d.name}\" directive"

/-- The arguments of `add_header name value`: a token name, a value of legal field bytes, and
not a framing header. -/
def headerArgs (d : Directive) : Except String (Bytes × Bytes) := do
  needArgs d 2 3; noBlock d
  match d.args with
  | [n, v] =>
    if !(isToken n && validValue v) then throw "invalid header in \"add_header\" directive"
    else if framingHeaders.contains (lowerB n) then
      throw s!"\"add_header {toStr n}\" is not allowed: the server frames every response itself, and a second framing header would let a client or a proxy read the response stream differently"
    else pure (n, v)
  | [_, _, flag] =>
    throw s!"the \"{toStr flag}\" parameter of \"add_header\" is not supported: leannginx applies add_header only to 2xx/3xx responses, so headers would be silently missing on error responses. Use the two-argument form."
  | _ => throw "invalid number of arguments in \"add_header\" directive"

/-- Fields `proxy_set_header` may not set: the proxy frames the upstream request itself
(`Content-Length`, `Transfer-Encoding`, `Expect`: the body is already read), owns the connection
(`Connection` and the hop-by-hop fields of RFC 9110 §7.6.1: `Keep-Alive`, `Proxy-Connection`,
`TE`, `Trailer`, `Upgrade`), and manages `Via` (loop detection, RFC 9110 §7.6.3) and
`Max-Forwards` (RFC 9110 §7.6.2). The proxy layer drops such entries too (`usableSets`). -/
def proxySetRefused : List Bytes :=
  [b!"content-length", b!"transfer-encoding", b!"connection", b!"upgrade", b!"keep-alive", b!"te",
   b!"trailer", b!"proxy-connection", b!"expect", b!"via", b!"max-forwards"]

/-- Variables a `proxy_set_header` value may use: the routing variables (`routeVarKnown`) and the
proxy's own (`$proxy_host`, `$proxy_port`, `$proxy_add_x_forwarded_for`). -/
def proxyVarKnown (n : Bytes) : Bool :=
  (routeVarKnown n && !isCapName n) || [b!"proxy_host", b!"proxy_port", b!"proxy_add_x_forwarded_for"].contains n

/-- The arguments of `proxy_set_header name value`: a token name that is not refused
(`proxySetRefused`) and not already set in this block, a value of legal field bytes whose
variables are all known (nginx refuses unknown variables too). An empty value means the field is
not sent. -/
def proxySetArgs (d : Directive) (cur : List (Bytes × Bytes)) : Except String (Bytes × Bytes) := do
  needArgs d 2 2; noBlock d
  match d.args with
  | [n, v] =>
    if !(isToken n && validValue v) then throw "invalid header in \"proxy_set_header\" directive"
    else if proxySetRefused.contains (lowerB n) then
      throw s!"\"proxy_set_header {toStr n}\" is not allowed: the proxy sets this field itself (it frames the upstream request, owns the connection, and uses Via and Max-Forwards against forwarding loops), so a configured value would make the request ambiguous or disable loop protection"
    else if cur.any (fun e => lowerB e.1 == lowerB n) then
      throw s!"\"proxy_set_header {toStr n}\" is duplicate"
    else match (varRefs (v.length + 1) v).find? (fun x => !proxyVarKnown x) with
      | some x => throw s!"unknown \"{toStr x}\" variable in \"proxy_set_header\" (or not supported by leannginx)"
      | none => pure (n, v)
  | _ => throw "invalid number of arguments in \"proxy_set_header\" directive"

/-- A size argument (`10k`, `1m`). -/
def sizeArg (d : Directive) : Except String Nat := do
  let a ← oneArg d
  match parseSize a with
  | some n => pure n
  | none => throw s!"\"{toStr d.name}\" directive invalid value"

/-- `gzip_comp_level`: 1..9. -/
def levelArg (d : Directive) : Except String Nat := do
  let a ← oneArg d
  match parseNat? a with
  | some n => if 1 ≤ n && n ≤ 9 then pure n else throw "\"gzip_comp_level\" must be between 1 and 9"
  | none => throw "\"gzip_comp_level\" directive invalid value"

/-- `on`/`off` without a block. -/
def flagArg (d : Directive) : Except String Bool := do
  noBlock d; onOff d.name d.args

/-- `error_page code… uri`: the (code, uri) pairs. -/
def errorPageArgs (d : Directive) : Except String (List (Nat × Bytes)) := do
  needArgs d 2 64; noBlock d
  let uri := d.args.getLast?.getD []
  let codes ← errorPageCodes d.args.dropLast
  pure (codes.map (·, uri))

/-! ### `limit_req`, `limit_conn` and their zones (nginx's `ngx_http_limit_req_module`,
`ngx_http_limit_conn_module`) -/

/-- The value of parameter `name=` among `args` (the first one). -/
def paramVal (name : Bytes) (args : List Bytes) : Option Bytes :=
  (args.find? (isPrefixB (name ++ b!"="))).map (·.drop (name.length + 1))

/-- A status code for `limit_req_status`/`limit_conn_status`: 400..599, as nginx, except 401 (a
401 must carry a challenge, RFC 9110 §11.6.1, which a limit cannot give). -/
def limitStatusArg (d : Directive) : Except String Nat := do
  let a ← oneArg d
  match parseNat? a with
  | some n => if 400 ≤ n && n ≤ 599 && n != 401 then pure n
              else throw s!"value must be between 400 and 599, and not 401, in \"{toStr d.name}\" directive"
  | none => throw s!"invalid value \"{toStr a}\" in \"{toStr d.name}\" directive"

/-- `limit_req zone=name [burst=n] [nodelay | delay=n]`: nginx refuses a missing zone, a burst or
delay that is not a positive number, unknown parameters, and a zone named twice in one block. -/
def limitReqArgs (d : Directive) (cur : List LimitReq) : Except String LimitReq := do
  needArgs d 1 3; noBlock d
  let some zone := paramVal b!"zone" d.args | throw "\"limit_req\" must have \"zone\" parameter"
  if zone.isEmpty then throw "\"limit_req\" must have \"zone\" parameter"
  let mut burst := 0
  let mut delay : Option Nat := some 0
  for a in d.args do
    if isPrefixB b!"zone=" a then pure ()
    else if isPrefixB b!"burst=" a then
      match parseNat? (a.drop 6) with
      | some n => if n == 0 then throw s!"invalid burst value \"{toStr a}\"" else burst := n
      | none => throw s!"invalid burst value \"{toStr a}\""
    else if isPrefixB b!"delay=" a then
      match parseNat? (a.drop 6) with
      | some n => if n == 0 then throw s!"invalid delay value \"{toStr a}\"" else delay := some n
      | none => throw s!"invalid delay value \"{toStr a}\""
    else if a == b!"nodelay" then delay := none
    else throw s!"invalid parameter \"{toStr a}\""
  if cur.any (·.zone == zone) then throw s!"limit_req \"{toStr zone}\" is duplicate"
  pure { zone, burst, delay }

/-- `limit_conn zone number`: 1..65535, as nginx, and a zone named once per block. -/
def limitConnArgs (d : Directive) (cur : List LimitConn) : Except String LimitConn := do
  needArgs d 2 2; noBlock d
  match d.args with
  | [zone, n] =>
    match parseNat? n with
    | some m =>
      if m == 0 then throw s!"invalid number of connections \"{toStr n}\""
      else if 65535 < m then throw "connection limit must be less 65536"
      else if cur.any (·.zone == zone) then throw s!"limit_conn \"{toStr zone}\" is duplicate"
      else pure { zone, max := m }
    | none => throw s!"invalid number of connections \"{toStr n}\""
  | _ => throw "invalid number of arguments in \"limit_conn\" directive"

/-- nginx's smallest zone (8 pages of 4 KiB). -/
def minZoneSize : Nat := 32768

/-- `zone=name:size` of a `limit_*_zone`: the name and the size in bytes (at least
`minZoneSize`, nginx: "zone … is too small"). -/
def zoneSpec (dn : Bytes) (args : List Bytes) : Except String (Bytes × Nat) :=
  match paramVal b!"zone" args with
  | none => .error s!"no zone in \"{toStr dn}\""
  | some z =>
    match splitFirst 58 z with
    | (name, some sz) =>
      if name.isEmpty then .error s!"invalid zone size \"zone={toStr z}\""
      else match parseSize sz with
        | some n => if n < minZoneSize then .error s!"zone \"{toStr name}\" is too small"
                    else .ok (name, n)
        | none => .error s!"invalid zone size \"zone={toStr z}\""
    | (_, none) => .error s!"invalid zone size \"zone={toStr z}\""

/-- The key of a `limit_*_zone`: only `$binary_remote_addr` (the client's address). -/
def zoneKeyOk (dn : Bytes) (args : List Bytes) : Except String Unit :=
  match args.head? with
  | some k =>
    if k == b!"$binary_remote_addr" then .ok ()
    else .error s!"\"{toStr dn}\" key \"{toStr k}\" is not supported: leannginx limits by the client's address only (\"$binary_remote_addr\")"
  | none => .error s!"invalid number of arguments in \"{toStr dn}\" directive"

/-- `rate=Nr/s` or `rate=Nr/m` in nginx's units (milli-requests per second, `N·1000/60` for
`r/m`, rounded down as nginx does); 1r/s when absent (nginx's default). -/
def rateArg (args : List Bytes) : Except String Nat :=
  match paramVal b!"rate" args with
  | none => .ok 1000
  | some r =>
    let (num, scale) :=
      if isPrefixB b!"s/r" r.reverse then (r.dropLast.dropLast.dropLast, 1)
      else if isPrefixB b!"m/r" r.reverse then (r.dropLast.dropLast.dropLast, 60)
      else (r, 1)
    match parseNat? num with
    | some n => if n == 0 || n * 1000 / scale == 0 then .error s!"invalid rate \"rate={toStr r}\""
                else .ok (n * 1000 / scale)
    | none => .error s!"invalid rate \"rate={toStr r}\""

/-- `limit_req_zone $binary_remote_addr zone=name:size rate=…`: every argument is the key, `zone=`
or `rate=` (nginx: "invalid parameter"); a zone name is declared once. A request state takes
64 bytes (`zoneSets`). -/
def reqZoneArgs (d : Directive) (cur : List ReqZone) : Except String ReqZone := do
  needArgs d 2 3; noBlock d
  zoneKeyOk d.name d.args
  for a in d.args.drop 1 do
    if !(isPrefixB b!"zone=" a || isPrefixB b!"rate=" a) then throw s!"invalid parameter \"{toStr a}\""
  let (name, size) ← zoneSpec d.name d.args
  let rate ← rateArg d.args
  if cur.any (·.name == name) then
    throw s!"limit_req_zone \"{toStr name}\" is already bound to key \"$binary_remote_addr\""
  pure { name, sets := zoneSets size 64, rate }

/-- `limit_conn_zone $binary_remote_addr zone=name:size` (a connection state takes 32 bytes). -/
def connZoneArgs (d : Directive) (cur : List ConnZone) : Except String ConnZone := do
  needArgs d 2 2; noBlock d
  zoneKeyOk d.name d.args
  let (name, size) ← zoneSpec d.name d.args
  if cur.any (·.name == name) then
    throw s!"limit_conn_zone \"{toStr name}\" is already bound to key \"$binary_remote_addr\""
  pure { name, sets := zoneSets size 32 }

/-- A settings directive (valid at http, server and location level, see `Known.ctxs`). Each
branch checks the arguments, then sets one field: once per block for single-valued ones
(`setOnce`), appending for `index`, `add_header` and `error_page`. -/
def elabSetting (k : Known) (d : Directive) (s : Settings) : Except String Settings :=
  match k with
  | .root => do
    let a ← pathArg d; let v ← setOnce d s.root a; pure { s with root := v }
  | .index => do
    needArgs d 1 64; noBlock d; pure { s with index := some (s.index.getD [] ++ d.args) }
  | .autoindex => do
    let a ← flagArg d; let v ← setOnce d s.autoindex a; pure { s with autoindex := v }
  | .addHeader => do
    let hv ← headerArgs d; pure { s with addHeaders := some (s.addHeaders.getD [] ++ [hv]) }
  | .errorPage => do
    let ps ← errorPageArgs d; pure { s with errorPages := some (s.errorPages.getD [] ++ ps) }
  | .defaultType => do
    let a ← oneArg d; let v ← setOnce d s.defaultType a; pure { s with defaultType := v }
  | .sslCertificate => do
    let a ← oneArg d; let v ← setOnce d s.sslCert a; pure { s with sslCert := v }
  | .sslCertificateKey => do
    let a ← oneArg d; let v ← setOnce d s.sslKey a; pure { s with sslKey := v }
  | .gzip => do
    let a ← flagArg d; let v ← setOnce d s.gzip a; pure { s with gzip := v }
  | .gzipVary => do
    let a ← flagArg d; let v ← setOnce d s.gzipVary a; pure { s with gzipVary := v }
  | .gzipTypes => do
    needArgs d 1 256; noBlock d; let v ← setOnce d s.gzipTypes (d.args.map lowerB)
    pure { s with gzipTypes := v }
  | .gzipMinLength => do
    let n ← sizeArg d; let v ← setOnce d s.gzipMinLength n; pure { s with gzipMinLength := v }
  | .gzipCompLevel => do
    let n ← levelArg d; let v ← setOnce d s.gzipLevel n; pure { s with gzipLevel := v }
  | .authBasic => do
    let a ← oneArg d; let v ← setOnce d s.authBasic (authArg a); pure { s with authBasic := v }
  | .authBasicUserFile => do
    let a ← oneArg d; let v ← setOnce d s.authUserFile a; pure { s with authUserFile := v }
  | .clientMaxBodySize => do
    let n ← sizeArg d; let v ← setOnce d s.maxBody n; pure { s with maxBody := v }
  | .allow => do
    let r ← accessArg d; pure { s with access := some (s.access.getD [] ++ [⟨true, r⟩]) }
  | .deny => do
    let r ← accessArg d; pure { s with access := some (s.access.getD [] ++ [⟨false, r⟩]) }
  | .proxySetHeader => do
    let e ← proxySetArgs d (s.proxyHeaders.getD [])
    pure { s with proxyHeaders := some (s.proxyHeaders.getD [] ++ [e]) }
  | .limitReq => do
    let r ← limitReqArgs d (s.limitReqs.getD [])
    pure { s with limitReqs := some (s.limitReqs.getD [] ++ [r]) }
  | .limitReqStatus => do
    let n ← limitStatusArg d; let v ← setOnce d s.limitReqStatus n; pure { s with limitReqStatus := v }
  | .limitConn => do
    let c ← limitConnArgs d (s.limitConns.getD [])
    pure { s with limitConns := some (s.limitConns.getD [] ++ [c]) }
  | .limitConnStatus => do
    let n ← limitStatusArg d; let v ← setOnce d s.limitConnStatus n; pure { s with limitConnStatus := v }
  | _ => .error s!"\"{toStr d.name}\" is not a settings directive"

/-- `try_files … =code`: the code must be written out (no variables) and be an error status
400..599 other than 401 (a 401 must carry a challenge, RFC 9110 §11.6.1). -/
def checkTryFiles (args : List Bytes) : Except String Unit :=
  match args.getLast? with
  | some (61 :: code) =>
    match parseNat? code with
    | some n => if 400 ≤ n && n ≤ 599 && n != 401 then .ok ()
                else .error s!"invalid code \"{toStr code}\" in \"try_files\" (it must be 400..599, not 401)"
    | none => .error s!"invalid code \"{toStr code}\" in \"try_files\" (a literal status code is required)"
  | _ => .ok ()

/-- The `error_log` directive: checked, and recorded only at main level. -/
def errorLogArgs (d : Directive) : Except String Unit := do needArgs d 1 2; noBlock d

def notAllowed (d : Directive) (ctx : Ctx) : Except String α :=
  .error s!"\"{toStr d.name}\" directive is not allowed here (in {ctx.name})"

/-- Location directives other than settings. -/
def locOwn (isRegex : Bool) (k : Known) (d : Directive) (l : Location) : Except String Location :=
  match k with
  | .alias => do
    let a ← pathArg d; let v ← setOnce d l.alias a; pure { l with alias := v }
  | .ret => do
    noBlock d; let r ← parseReturn d.args; pure { l with ret := l.ret <|> some r }
  | .tryFiles => do
    needArgs d 2 64; noBlock d; checkTryFiles d.args
    let v ← setOnce d l.tryFiles d.args; pure { l with tryFiles := v }
  | .proxyPass => do
    let a ← oneArg d; let u0 ← parseUpstream a; let u ← upCaps isRegex a u0
    let v ← setOnce d l.proxy u; pure { l with proxy := v }
  | .errorLog => do errorLogArgs d; pure l
  | _ => notAllowed d .location

/-- One directive of a location body. Settings go to `l.s` (and only there); the location's own
directives never touch `l.s` (it is restored, so that this holds by construction). -/
def locStep (isRegex : Bool) (l : Location) (d : Directive) : Except String Location := do
  match ← classify .location d with
  | none => pure l
  | some k =>
    if k.isSetting then (fun s => { l with s }) <$> elabSetting k d l.s
    else (fun l2 => { l2 with s := l.s }) <$> locOwn isRegex k d l

def LocKind.isRegex : LocKind → Bool | .regex _ => true | _ => false

def locHead (args : List Bytes) : Except String (LocKind × Bytes) :=
  match args with
  | [u] =>
    if u.head? == some 64 then .error "named locations (@name) are not supported"
    else .ok (LocKind.pre, u)
  | [m, u] =>
    if m == b!"=" then .ok (LocKind.exact, u)
    else if m == b!"^~" then .ok (LocKind.noRegex, u)
    else if m == b!"~" || m == b!"~*" then
      match compileRegex (m == b!"~*") u with
      | .ok re => .ok (LocKind.regex re, u)
      | .error e => .error s!"{e} in location \"{toStr u}\""
    else .error s!"invalid location modifier \"{toStr m}\""
  | _ => .error "invalid number of arguments in \"location\" directive"

/-- The case mode a regex location was compiled with (`~*`: `true`), read back from its regex. -/
def capCi (pat : Bytes) (re : Re) : Bool :=
  match compileRegex false pat with
  | .ok r => !(r == re)
  | .error _ => true

/-- The capture program of a regex location (`none` for other locations). -/
def capCompile (l : Location) : Option (Except String CapProg) :=
  match l.kind with
  | .regex re => some (compileCap (capCi l.uri re) l.uri)
  | _ => none

def capProgOf (l : Location) : Option CapProg :=
  match capCompile l with
  | some (.ok P) => some P
  | _ => none

/-- A text refers to a regex capture (`$1` … `$9`). -/
def hasCapRef (b : Bytes) : Bool := (varRefs (b.length + 1) b).any isCapName

/-- The location's `return`, `try_files` or `proxy_pass` uses regex captures. -/
def locUsesCaps (l : Location) : Bool :=
  (match l.ret with | some (_, some t) => hasCapRef t | _ => false) ||
  (l.tryFiles.getD []).any hasCapRef ||
  (match l.proxy with | some up => up.capTail.isSome | none => false)

def elabLocation (d : Directive) : Except String Location := do
  let (kind, uri) ← locHead d.args
  unless kind.isRegex || uri.head? == some 47 do throw s!"location \"{toStr uri}\" must start with \"/\""
  let some body := d.block | throw "directive \"location\" has no opening \"{\""
  let l ← foldBody (locStep kind.isRegex) { kind, uri } body
  if kind.isRegex && l.alias.isSome then
    throw "\"alias\" in a regex location is not supported by leannginx; use \"root\""
  if locUsesCaps l then
    match capCompile l with
    | some (.error e) => throw s!"{e} (needed for the regex captures of location \"{toStr uri}\")"
    | _ => pure ()
  if l.alias.isSome && l.s.root.isSome then throw "\"alias\" directive is duplicate, \"root\" directive was specified earlier"
  pure l

/-- Locations nginx would refuse as duplicates have the same key: `=` locations share one
namespace, prefix and `^~` locations another. Regex locations have none. -/
def locKey (l : Location) : Option (Bool × Bytes) :=
  match l.kind with
  | .exact => some (true, l.uri)
  | .pre | .noRegex => some (false, l.uri)
  | .regex _ => none

/-- Server directives other than settings and `location`. -/
def serverOwn (k : Known) (d : Directive) (sv : Server) : Except String Server :=
  match k with
  | .listen => do
    noBlock d; let l ← parseListen d.args; pure { sv with listens := sv.listens ++ [l] }
  | .serverName => do
    needArgs d 1 64; noBlock d
    if d.args.any (·.head? == some 126) then throw "regex server names are not supported"
    if d.args.any (fun a => !serverNameOk a) then
      throw "only exact names, \"*.example.com\" and \".example.com\" are supported in \"server_name\" (a trailing wildcard such as \"www.example.*\" would never match)"
    pure { sv with names := sv.names ++ d.args.map lowerB }
  | .ret => do
    noBlock d; let r ← parseReturn d.args; pure { sv with ret := sv.ret <|> some r }
  | .errorLog => do errorLogArgs d; pure sv
  | _ => notAllowed d .server

/-- A `location` block, appended to the server's locations unless one with the same `locKey`
exists ("duplicate location"). -/
def addLocation (sv : Server) (d : Directive) : Except String Server := do
  let l ← elabLocation d
  if (locKey l).isSome && sv.locations.any (fun l' => decide (locKey l' = locKey l)) then
    throw s!"duplicate location \"{toStr l.uri}\""
  pure { sv with locations := sv.locations ++ [l] }

/-- One directive of a server body. Only settings touch `sv.s` and only `location` touches
`sv.locations` (both restored otherwise, so this holds by construction). -/
def serverStep (sv : Server) (d : Directive) : Except String Server := do
  match ← classify .server d with
  | none => pure sv
  | some k =>
    if k.isSetting then (fun s => { sv with s }) <$> elabSetting k d sv.s
    else if k = .location then addLocation sv d
    else (fun sv2 => { sv2 with s := sv.s, locations := sv.locations }) <$> serverOwn k d sv

/-- A block-opening directive that takes no arguments (`http`, `events`, `server`, `types`). -/
def blockBody (d : Directive) : Except String (List Directive) :=
  if !d.args.isEmpty then .error s!"invalid number of arguments in \"{toStr d.name}\" directive"
  else match d.block with
    | some b => .ok b
    | none => .error s!"directive \"{toStr d.name}\" has no opening \"\{\""

/-- A server without `listen` listens on port 80 on every address (nginx's default). -/
def withDefaultListen (sv : Server) : Server :=
  if sv.listens.isEmpty then { sv with listens := [{ addr := none, port := 80, default := false }] } else sv

/-- A host name or address as compared for loop detection: lower case, `localhost` as
`127.0.0.1`. -/
def loopHostNorm (h : String) : Bytes :=
  let b := lowerB (ofStr h)
  if b == b!"localhost" || b == b!"localhost." then b!"127.0.0.1" else b

/-- An address that reaches this machine whatever interface it is bound to: 127.0.0.0/8, `::1`,
and the "any" addresses `0.0.0.0` and `::` (connecting to them reaches the local host). -/
def loopbackHost (h : String) : Bool :=
  let b := loopHostNorm h
  isPrefixB b!"127." b || b == b!"::1" || b == b!"0:0:0:0:0:0:0:1" || b == b!"0.0.0.0" ||
  b == b!"::" || b == b!"0:0:0:0:0:0:0:0"

/-- Does `proxy_pass` to `up` reach listener `l` of the same server? Same port, and the host is
the listener's own address, or a loopback/any address when the listener is on every address
(no address, `0.0.0.0` or `::`). A host name that only resolves to this machine at run time
cannot be seen here; the `Via` check catches that loop at run time (`proxyPlan`). -/
def proxyHitsListen (up : Upstream) (l : Listen) : Bool :=
  l.port == up.port &&
  match l.addr with
  | none => loopbackHost up.host
  | some a =>
    loopHostNorm a == loopHostNorm up.host ||
    ((loopHostNorm a == b!"0.0.0.0" || loopHostNorm a == b!"::") && loopbackHost up.host)

/-- The first location whose `proxy_pass` reaches one of the server's own listeners. -/
def selfProxy (sv : Server) : Option (Location × Upstream × Listen) :=
  sv.locations.findSome? fun loc => loc.proxy.bind fun up =>
    (sv.listens.find? (proxyHitsListen up)).map fun l => (loc, up, l)

/-- `nginx -t` refuses a `proxy_pass` that points back at the server it is in (RFC 9110 §7.6: an
intermediary must not forward a message to itself unless protected from a loop). -/
def checkSelfProxy (sv : Server) : Except String Unit :=
  match selfProxy sv with
  | some (loc, up, l) =>
    let at_ := match l.addr with | some a => a | none => "*"
    .error s!"\"proxy_pass http://{up.host}:{up.port}\" in location \"{toStr loc.uri}\" points back at this server (it listens on {at_}:{l.port}): every request would be forwarded to itself until connections run out (RFC 9110 §7.6). Point \"proxy_pass\" at the backend's own address and port"
  | none => .ok ()

/-- A redirect `return` text of a server or one of its locations that uses `$server_name`. -/
def serverNameRedirect (sv : Server) : Option Bytes :=
  (sv.ret :: sv.locations.map (·.ret)).findSome? fun r =>
    match r with
    | some (c, some t) =>
      if [301, 302, 303, 307, 308].contains c && (varRefs (t.length + 1) t).contains b!"server_name"
      then some t else none
    | _ => none

/-- `nginx -t` refuses a redirect that writes `$server_name` in a server without a name: the
variable is empty there, so `https://$server_name$request_uri` would have no host (for
`GET //evil.com/x`, `https:////evil.com/x`, which browsers read as `evil.com`). -/
def checkRedirectHost (sv : Server) : Except String Unit :=
  if (sv.names.headD []).isEmpty then
    match serverNameRedirect sv with
    | some t => .error s!"\"return … {toStr t}\" uses $server_name, but this server has no (or an empty) first \"server_name\": the redirect would have no host. Name the server or write the host"
    | none => .ok ()
  else .ok ()

def elabServer (d : Directive) : Except String Server := do
  let body ← blockBody d
  let sv ← foldBody serverStep {} body
  checkSelfProxy (withDefaultListen sv)
  checkRedirectHost (withDefaultListen sv)
  pure (withDefaultListen sv)

/-- `types { type ext…; }` entries in text order, as (extension, type). -/
def typesEntries : List Directive → Except String (List (Bytes × Bytes))
  | [] => .ok []
  | c :: cs => do
    noBlock c
    let rest ← typesEntries cs
    pure (c.args.map (fun e => (lowerB e, c.name)) ++ rest)

/-- http directives other than settings and `server`. -/
def httpOwn (k : Known) (d : Directive) (h : HttpConf) : Except String HttpConf :=
  match k with
  | .types => do
    -- `HttpConf.types` is searched front to back (`List.lookup`); the *last* mapping of an
    -- extension wins in nginx, so the table is kept newest first.
    let t ← typesEntries (← blockBody d)
    pure { h with types := t.reverse ++ h.types }
  | .accessLog => do
    needArgs d 1 4; noBlock d
    pure { h with accessLog := match d.args with | a :: _ => if a == b!"off" then none else some a | [] => none }
  | .keepaliveTimeout => do
    needArgs d 1 2; noBlock d
    match d.args.head? >>= parseTime with
    | some t => pure { h with keepaliveTimeout := t }
    | none => throw "\"keepalive_timeout\" directive invalid value"
  | .serverTokens => do
    noBlock d; let v ← onOff d.name d.args; pure { h with serverTokens := v }
  | .errorLog => do errorLogArgs d; pure h
  | .limitReqZone => do
    let z ← reqZoneArgs d h.reqZones; pure { h with reqZones := h.reqZones ++ [z] }
  | .limitConnZone => do
    let z ← connZoneArgs d h.connZones; pure { h with connZones := h.connZones ++ [z] }
  | _ => notAllowed d .http

/-- One directive of the http body. Only settings touch `h.s` and only `server` touches
`h.servers` (both restored otherwise). -/
def httpStep (h : HttpConf) (d : Directive) : Except String HttpConf := do
  match ← classify .http d with
  | none => pure h
  | some k =>
    if k.isSetting then (fun s => { h with s }) <$> elabSetting k d h.s
    else if k = .server then do
      let sv ← elabServer d
      pure { h with servers := h.servers ++ [{ sv with idx := h.servers.length }] }
    else (fun h2 => { h2 with s := h.s, servers := h.servers }) <$> httpOwn k d h

/-- The settings of every level of the http block: http, each server, each of its locations. -/
def allSettings (h : HttpConf) : List Settings :=
  h.s :: h.servers.flatMap fun sv => sv.s :: sv.locations.map (·.s)

/-- Every `limit_req`/`limit_conn` names a zone its `limit_*_zone` declares, and no name is
declared for both (nginx: "zero size shared memory zone", "already declared for a different
use"). -/
def checkLimitZones (h : HttpConf) : Except String Unit :=
  match h.reqZones.find? (fun z => h.connZones.any (·.name == z.name)) with
  | some z => .error s!"the shared memory zone \"{toStr z.name}\" is already declared for a different use"
  | none =>
    match (allSettings h).findSome? (fun s =>
        ((s.limitReqs.getD []).find? (fun r => !h.reqZones.any (·.name == r.zone))).map (·.zone)) with
    | some n => .error s!"zero size shared memory zone \"{toStr n}\" (no \"limit_req_zone\" declares it)"
    | none =>
      match (allSettings h).findSome? (fun s =>
          ((s.limitConns.getD []).find? (fun c => !h.connZones.any (·.name == c.zone))).map (·.zone)) with
      | some n => .error s!"zero size shared memory zone \"{toStr n}\" (no \"limit_conn_zone\" declares it)"
      | none => .ok ()

def elabHttp (d : Directive) : Except String HttpConf := do
  let h ← foldBody httpStep {} (← blockBody d)
  checkLimitZones h
  pure h

/-- `events { … }`: `worker_connections` sets the connection limit; the other directives nginx
allows here tune its event loop and have no effect (`Known.ctxs`); anything else is refused. -/
def eventsStep (wc : Option Nat) (e : Directive) : Except String (Option Nat) := do
  match ← classify .events e with
  | some .workerConnections => do
    let a ← oneArg e
    match parseNat? a with
    | some n => if n ≥ 1 then setOnce e wc n
                else throw "invalid value \"0\" in \"worker_connections\" directive"
    | none => throw s!"invalid value \"{toStr a}\" in \"worker_connections\" directive"
  | _ => do needArgs e 1 1; noBlock e; pure wc

/-- State of the main level: the configuration so far and which singletons were seen. -/
structure MainSt where
  cfg : Config := {}
  http : Bool := false
  events : Bool := false
  workers : Bool := false

/-- Main-level directives other than `http`. -/
def mainOwn (k : Known) (d : Directive) (st : MainSt) : Except String MainSt :=
  match k with
  | .events => do
    if st.events then throw "\"events\" directive is duplicate"
    let wc ← foldBody eventsStep none (← blockBody d)
    pure { st with events := true,
                   cfg := { st.cfg with workerConnections := wc.getD st.cfg.workerConnections } }
  | .workerProcesses => do
    let a ← oneArg d
    if st.workers then throw "\"worker_processes\" directive is duplicate"
    if a == b!"auto" then pure { st with workers := true, cfg := { st.cfg with workers := none } }
    else match parseNat? a with
      | some n =>
        if n ≥ 1 then pure { st with workers := true, cfg := { st.cfg with workers := some n } }
        else throw "invalid value \"0\" in \"worker_processes\" directive"
      | none => throw s!"invalid value \"{toStr a}\" in \"worker_processes\" directive"
  | .errorLog => do
    errorLogArgs d; pure { st with cfg := { st.cfg with errorLog := d.args.head? } }
  | _ => notAllowed d .main

/-- One main-level directive. Only `http` sets `st.http` and `st.cfg.http` (restored otherwise). -/
def mainStep (st : MainSt) (d : Directive) : Except String MainSt := do
  match ← classify .main d with
  | none => pure st
  | some k =>
    if k = .http then do
      if st.http then throw "\"http\" directive is duplicate"
      let h ← elabHttp d
      pure { st with http := true, cfg := { st.cfg with http := h } }
    else
      (fun st2 => { st2 with http := st.http, cfg := { st2.cfg with http := st.cfg.http } }) <$>
        mainOwn k d st

/-- The warning for an `allow`/`deny` network written with host bits set (nginx: "low address bits
of … are meaningless"); the rule uses the masked network. -/
def accessWarning (n : Bytes) (args : List Bytes) : List String :=
  if n == b!"allow" || n == b!"deny" then
    match args with
    | [a] => match parseAccessAddr a with
      | some (_, true) => [s!"low address bits of {toStr a} are meaningless (in \"{toStr n}\"; the host bits are ignored)"]
      | _ => []
    | _ => []
  else []

/-- The warning `nginx -t` prints for a directive of `ignoredDirectives`. -/
def ignoredWarning (n : Bytes) : String :=
  s!"directive \"{toStr n}\" is accepted but has no effect in leannginx"

/-- Warnings for accepted directives that have no effect (`ignoredDirectives`) and for
`allow`/`deny` networks with host bits set, in text order, over the blocks elaboration walks
(`http`, `server`, `location`). -/
def configWarnings : List Directive → List String
  | [] => []
  | .mk n args b :: rest =>
    (if ignoredDirectives.contains n then [ignoredWarning n] else []) ++
    accessWarning n args ++
    (match b with
     | some body => if n == b!"http" || n == b!"server" || n == b!"location" then configWarnings body else []
     | none => []) ++
    configWarnings rest

/-! ### A regex location that takes requests away from a protected prefix

nginx checks regex locations after the longest prefix and lets the first matching regex win over
a plain (not `^~`) prefix. With `location /vault/ { auth_basic …; }` and `location ~ \.png$ { }`,
`GET /vault/x.png` is answered by the regex location, without the password (nginx does the same).
`nginx -t` warns about every such pair (`regexShadows`); `regexShadows_sound` (`SpecRouting.lean`)
proves that without a warning, a regex location chosen for a URI under a plain prefix location
refuses whatever that prefix location refuses. -/

/-- `auth_basic` is on in these (effective) settings. -/
def Settings.authOn (s : Settings) : Bool :=
  match s.authBasic with
  | some (some _) => true
  | _ => false

/-- The effective settings of location `l` of `sv` (the same merge as `effective` in `Route.lean`). -/
def mergedSettings (h : HttpConf) (sv : Server) (l : Location) : Settings := l.s.merge (sv.s.merge h.s)

/-- `s` refuses at least what `p` refuses: if `p` has `auth_basic` on, so has `s`, with the same
user file; and if `p`'s `allow`/`deny` list has a `deny`, `s` has the same list. -/
def guardCovers (s p : Settings) : Bool :=
  (!p.authOn || (s.authOn && decide (s.authUserFile = p.authUserFile))) &&
  ((p.access.getD []).all (·.allow) || decide (s.access.getD [] = p.access.getD []))

/-- Can regex `re` match a URI that starts with `pfx`? `false` only when it cannot (the
derivative by `pfx` has an empty language). -/
def regexMayMatchUnder (re : Re) (pfx : Bytes) : Bool := (re.derivs pfx).maybeNonEmpty

/-- `s` refuses someone: `auth_basic` is on, or its `allow`/`deny` list has a `deny`. -/
def Settings.guards (s : Settings) : Bool := s.authOn || !(s.access.getD []).all (·.allow)

/-- The pairs (plain prefix location `p`, regex location `r`) of a server where `r` can match a
URI under `p` and does not refuse everything `p` refuses, or where `p` refuses someone and `r` has
a `return` (which answers before any password or `allow`/`deny` check, as in nginx, so even a
regex location with `p`'s own protection would answer everyone with it). -/
def regexShadows (h : HttpConf) (sv : Server) : List (Location × Location) :=
  sv.locations.flatMap fun p =>
    if p.kind == .pre then
      sv.locations.filterMap fun r =>
        match r.kind with
        | .regex re =>
          if regexMayMatchUnder re p.uri &&
              (!guardCovers (mergedSettings h sv r) (mergedSettings h sv p) ||
                (r.ret.isSome && (mergedSettings h sv p).guards))
          then some (p, r) else none
        | _ => none
    else []

/-- The `nginx -t` warning for one pair of `regexShadows`. -/
def shadowWarning (h : HttpConf) (sv : Server) (p r : Location) : String :=
  if guardCovers (mergedSettings h sv r) (mergedSettings h sv p) then
    s!"regex location \"{toStr r.uri}\" can match URIs under location \"{toStr p.uri}\" and then answers them instead (a regex wins over a plain prefix, as in nginx), and its \"return\" answers before any auth_basic or allow/deny check, so those URIs get that answer without the protection of \"{toStr p.uri}\"; write \"location ^~ {toStr p.uri}\" or remove the return"
  else
    s!"regex location \"{toStr r.uri}\" can match URIs under location \"{toStr p.uri}\" and then answers them instead (a regex wins over a plain prefix, as in nginx), but it does not require the same auth_basic and allow/deny, so those URIs are served without that protection; write \"location ^~ {toStr p.uri}\" or give the regex location the same protection"

/-- The `nginx -t` warnings for `regexShadows`, server by server. -/
def shadowWarnings (h : HttpConf) : List String :=
  h.servers.flatMap fun sv => (regexShadows h sv).map fun (p, r) => shadowWarning h sv p r

/-- The prefix locations with an `alias` that has no trailing `/`. nginx appends the rest of the
URI to such an alias as written, so a rest that does not start with `/` names a path beside the
alias's folder (`location /img { alias /srv/img; }`: `/img.bak/secret` → `/srv/img.bak/secret`;
`location /img/ { alias /srv/img; }`: `/img/a` → `/srv/imga`). leannginx answers those requests
404 (`Route.aliasLeaves`), so its answers differ from nginx's there, and `nginx -t` says so. -/
def aliasWarnings (h : HttpConf) : List String :=
  h.servers.flatMap fun sv => sv.locations.filterMap fun l =>
    match l.alias with
    | some a =>
      if (l.kind == .pre || l.kind == .noRegex) && a.getLast? != some 47 then
        some s!"alias \"{toStr a}\" in location \"{toStr l.uri}\" has no trailing \"/\": nginx appends the rest of the URI to it as written, so \"{toStr l.uri}x\" would be served from \"{toStr a}x\", beside the alias's folder; leannginx answers such requests 404. End the location's path and the alias with \"/\" to serve only the alias's folder"
      else none
    | none => none

/-- A `listen` whose address and port another `listen` also names, one with `ssl` and the other
without. The server opens one socket per address and port, so such a pair would put the plain
server behind TLS, with another server's certificate; `nginx -t` refuses it (nginx itself would
also speak TLS to both). -/
def sslConflict (servers : List Server) : Option Listen :=
  let ls := servers.flatMap (·.listens)
  ls.find? fun l => ls.any fun l' => l'.addr == l.addr && l'.port == l.port && l'.ssl != l.ssl

/-- Zones keep their state in the process: with more than one worker process each would let
through its own share, so `nginx -t` refuses zones unless `worker_processes 1`. -/
def limitWorkers (cfg : Config) : Except String Unit :=
  if (cfg.http.reqZones.isEmpty && cfg.http.connZones.isEmpty) || cfg.workers == some 1 then .ok ()
  else .error "\"limit_req_zone\" and \"limit_conn_zone\" need \"worker_processes 1\": leannginx keeps a zone's state in one process (no shared memory), so with several worker processes each would let through the whole limit"

/-- Elaborate the directive tree (after `include` expansion). Returns the config and warnings. -/
def elabConfig (ds : List Directive) : Except String (Config × List String) := do
  let st ← foldBody mainStep {} ds
  if !st.http then throw "no \"http\" block in the configuration"
  match sslConflict st.cfg.http.servers with
  | some l =>
    throw s!"\"listen {l.addr.getD "*"}:{l.port}\" is used with \"ssl\" in one server and without it in another: leannginx opens one socket per address and port, so use \"ssl\" on all of them or on none"
  | none => do
    limitWorkers st.cfg
    pure (st.cfg, configWarnings ds ++ shadowWarnings st.cfg.http ++ aliasWarnings st.cfg.http)

end LeanNginx
