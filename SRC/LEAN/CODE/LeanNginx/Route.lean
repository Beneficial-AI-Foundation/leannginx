import LeanNginx.Config
/-!
# Request routing (pure)

Given the configuration and a parsed request, decide what to do: serve a file, list a
directory, redirect, return a fixed response, proxy, or answer with an error. Routing needs to
know which paths exist, so `route` returns a small program (`Step`) that asks `stat` questions;
the IO layer answers them with real `stat` calls, and the specs quantify over *every* possible
answer (`Step.run` with an arbitrary oracle).

Locations are matched like nginx (exact `=` first, then the longest prefix), on the normalised
URI. File paths are always `base ++ "/" ++ seg₁ ++ "/" ++ …` with `base` a configured `root` or
`alias` and every segment `Safe`; the spec `route_confined` proves it, which rules out path
traversal (including the classic `alias` off-by-slash bug) by construction.
-/
namespace LeanNginx

/-! ## Server and location selection -/

def isSuffixB (s b : Bytes) : Bool := s.reverse.isPrefixOf b.reverse

/-- `example.com`, `*.example.com` (sub-domains only), `.example.com` (both). -/
def nameMatches (pat host : Bytes) : Bool :=
  if pat.take 2 == b!"*." then isSuffixB (pat.drop 1) host
  else if pat.head? == some 46 then host == pat.drop 1 || isSuffixB pat host
  else pat == host

def serversOn (servers : List Server) (port : Nat) : List Server :=
  servers.filter fun s => s.listens.any (·.port == port)

/-! ### The connection's local address

nginx first takes the servers of the address and port the connection was accepted on, and only
then looks at `Host` ("How nginx processes a request"): a server with `listen 127.0.0.1:8080` is
never a candidate for a connection to another address, and a connection to `127.0.0.1:8080` only
sees the servers that name that address, if there are any. The shell reads the socket's local
address (`getsockname`) and runs everything on `HttpConf.atLocal`. -/

/-- An IPv4-mapped IPv6 address (`::ffff:a.b.c.d`, what a dual-stack socket reports for an IPv4
peer) as that IPv4 address; every other address as it is. -/
def ClientAddr.unmapped : ClientAddr → ClientAddr
  | .v6 a => if isV4Mapped a then .v4 (a % 2 ^ 32) else .v6 a
  | c => c

/-- The address a `listen` names: `none` for every address (a bare port, `*`, `0.0.0.0`, `[::]`),
else the IPv4/IPv6 address it names (IPv4-mapped IPv6 as IPv4). Text that is neither is
`some .unknown`, which no connection matches (`nginx -t` refuses it: `parseListen`). -/
def listenAddr (l : Listen) : Option ClientAddr :=
  match l.addr with
  | none => none
  | some s =>
    match parseV4 (ofStr s) with
    | some n => if n == 0 then none else some (.v4 n)
    | none =>
      match parseV6 (ofStr s) with
      | some n => if n == 0 then none else some (ClientAddr.v6 n).unmapped
      | none => some .unknown

/-- `l` takes connections to local address `la` on `port` because it names that address. -/
def Listen.onAddr (l : Listen) (la : ClientAddr) (port : Nat) : Bool :=
  l.port == port && la.unmapped != .unknown && listenAddr l == some la.unmapped

/-- `l` takes connections to every local address on `port`. -/
def Listen.onAny (l : Listen) (port : Nat) : Bool := l.port == port && listenAddr l == none

/-- `sv` with only its `listen`s that satisfy `p`, or nothing if it has none. -/
def Server.keepListens (p : Listen → Bool) (sv : Server) : Option Server :=
  if (sv.listens.filter p).isEmpty then none else some { sv with listens := sv.listens.filter p }

/-- The servers a connection accepted on local address `la` and `port` can reach: those with a
`listen` naming `la`, if any, else those listening on every address. Each keeps only those
`listen`s, so a `default_server` written for another address does not count. -/
def localServers (servers : List Server) (la : ClientAddr) (port : Nat) : List Server :=
  let named := servers.filterMap (Server.keepListens (·.onAddr la port))
  if named.isEmpty then servers.filterMap (Server.keepListens (·.onAny port)) else named

/-- The `http` configuration as a connection to `la`:`port` sees it (`localServers`). -/
def HttpConf.atLocal (h : HttpConf) (la : ClientAddr) (port : Nat) : HttpConf :=
  { h with servers := localServers h.servers la port }

/-- The configuration as a connection to `la`:`port` sees it; the shell serves each connection
with this. -/
def Config.atLocal (c : Config) (la : ClientAddr) (port : Nat) : Config :=
  { c with http := c.http.atLocal la port }

/-- How well a server's wildcard names (`*.dom`, `.dom`) match `h`: the length of the longest
one that does, 0 if none. -/
def wildScore (h : Bytes) (s : Server) : Nat :=
  (s.names.filter fun p => (p.head? == some 42 || p.head? == some 46) && nameMatches p h).foldl
    (fun m p => max m p.length) 0

/-- The server whose wildcard name matches `h` most specifically (longest name; the first one on
a tie), as nginx does: `*.api.example.com` beats `*.example.com` for `x.api.example.com`. -/
def bestWildcard (h : Bytes) (cands : List Server) : Option Server :=
  (cands.foldl (wildStep h) none).map (·.1)
where
  /-- Keep the better of the best so far and `s` (strictly longer wins). -/
  wildStep (h : Bytes) (best : Option (Server × Nat)) (s : Server) : Option (Server × Nat) :=
    let k := wildScore h s
    if k == 0 then best
    else match best with
      | none => some (s, k)
      | some (b, kb) => if kb < k then some (s, k) else some (b, kb)

/-- A server that has the empty name: `server_name ""`, or no `server_name` at all (nginx's
default is `server_name ""`). nginx gives it the requests without a host. -/
def Server.hasEmptyName (s : Server) : Bool := s.names.isEmpty || s.names.contains []

/-- nginx order: exact name, then the longest matching wildcard, then the `default_server`, then
the first server. A request without a host (HTTP/1.0 without `Host`) goes to the first server
with the empty name (`server_name ""` or none), else to the `default_server`, then the first
server, as nginx does. -/
def selectServer (servers : List Server) (port : Nat) (host : Option Bytes) : Option Server :=
  let cands := serversOn servers port
  let byName := match host with
    | some h => (cands.find? (·.names.contains h)) <|> bestWildcard h cands
    | none => cands.find? (·.hasEmptyName)
  byName <|> cands.find? (·.listens.any fun l => l.port == port && l.default) <|> cands.head?

/-- The port's default server: its `default_server`, else its first server. -/
def defaultServer (servers : List Server) (port : Nat) : Option Server :=
  (serversOn servers port).find? (·.listens.any fun l => l.port == port && l.default) <|>
    (serversOn servers port).head?

/-- nginx's `$server_name`: the first name in the server's `server_name`, or empty. -/
def Server.primaryName (sv : Server) : Bytes := sv.names.headD []

def matchesLoc (l : Location) (uri : Bytes) : Bool :=
  match l.kind with
  | .exact => l.uri == uri
  | .regex re => regexMatches re uri
  | _ => isPrefixB l.uri uri

/-- `location /p` or `location ^~ /p`. -/
def isPrefixLoc (l : Location) : Bool :=
  match l.kind with
  | .pre | .noRegex => true
  | _ => false

/-- A regex location whose regex matches `uri`. -/
def regexHit (uri : Bytes) (l : Location) : Bool :=
  match l.kind with
  | .regex re => regexMatches re uri
  | _ => false

/-- The longest-`uri` location (the first one on ties). -/
def longest : List Location → Option Location → Option Location
  | [], best => best
  | l :: ls, best =>
    longest ls (match best with
      | none => some l
      | some b => if b.uri.length < l.uri.length then some l else some b)

/-- nginx's order: an exact `=` match; else the longest matching prefix, unless a regex
location matches (first in configuration order), which wins over a plain prefix but not over
a `^~` prefix. -/
def selectLocation (locs : List Location) (uri : Bytes) : Option Location :=
  match locs.find? (fun l => l.kind == .exact && l.uri == uri) with
  | some l => some l
  | none =>
    match longest (locs.filter fun l => isPrefixLoc l && isPrefixB l.uri uri) none with
    | some p => if p.kind == .noRegex then some p else some ((locs.find? (regexHit uri)).getD p)
    | none => locs.find? (regexHit uri)

/-! ## Variables (`$uri`, `$host`, …) -/

structure Vars where
  uri : Bytes
  requestUri : Bytes
  args : Bytes
  host : Bytes
  method : Bytes
  remoteAddr : Bytes
  serverPort : Bytes
  scheme : Bytes := b!"http"
  /-- `$server_name`: the primary (first) name of the server that took the request, from the
  configuration, never from the request (see `Server.primaryName`). -/
  serverName : Bytes := []
  /-- The client's address (the TCP peer, set by the shell), for `allow`/`deny`. It is not a
  `$variable`; `$remote_addr` is its text. -/
  client : ClientAddr := .unknown
  /-- The request's header fields (names lower case), for `$http_NAME` and `$cookie_NAME`. -/
  headers : List (Bytes × Bytes) := []
  /-- What the limiter decided so far for this request (`limit_req`, `limit_conn`); not a
  `$variable`. -/
  gates : Gates := {}
  /-- The regex captures of the location being routed, by number (`$1` is `caps[1]`; an unset
  group is empty), set per hop by `locCaps`. -/
  caps : List Bytes := []
  deriving Repr, Inhabited

def Vars.lookup (v : Vars) (name : Bytes) : Option Bytes :=
  if name == b!"uri" || name == b!"document_uri" then some v.uri
  else if name == b!"request_uri" then some v.requestUri
  else if name == b!"args" || name == b!"query_string" then some v.args
  else if name == b!"is_args" then some (if v.args.isEmpty then [] else b!"?")
  else if name == b!"host" then some v.host
  else if name == b!"server_name" then some v.serverName
  else if name == b!"request_method" then some v.method
  else if name == b!"remote_addr" then some v.remoteAddr
  else if name == b!"server_port" then some v.serverPort
  else if name == b!"scheme" then some v.scheme
  else if isCapName name then some (v.caps.getD ((name.headD 0).toNat - 48) [])
  else if isPrefixB b!"arg_" name && 4 < name.length then some ((argValue v.args (name.drop 4)).getD [])
  else if isPrefixB b!"http_" name && 5 < name.length then
    some (joinWith b!", " (headerVals v.headers (httpVarField (name.drop 5))))
  else if isPrefixB b!"cookie_" name && 7 < name.length then
    some ((cookieValue v.headers (name.drop 7)).getD [])
  else none

def isVarChar (c : UInt8) : Bool := isAlpha c || isDigit c || c == 95

def takeVarChars : Bytes → Bytes × Bytes
  | c :: rest => if isVarChar c then let (a, b) := takeVarChars rest; (c :: a, b) else ([], c :: rest)
  | [] => ([], [])

/-- The variable name after `$` (or `${`): a regex capture is one digit `1`…`9` (nginx reads
`$12` as `$1` and `2`), any other name the longest run of name bytes. -/
def takeVarName : Bytes → Bytes × Bytes
  | c :: rest => if isCapName [c] then ([c], rest) else takeVarChars (c :: rest)
  | [] => ([], [])

def expandAux (v : Vars) : Nat → Bytes → Bytes
  | 0, b => b
  | _, [] => []
  | fuel + 1, 36 :: 123 :: rest =>
    let (n, r) := takeVarName rest
    match r, v.lookup n with
    | 125 :: r', some val => val ++ expandAux v fuel r'
    | _, _ => 36 :: 123 :: expandAux v fuel rest
  | fuel + 1, 36 :: rest =>
    let (n, r) := takeVarName rest
    match v.lookup n with
    | some val => if n.isEmpty then 36 :: expandAux v fuel rest else val ++ expandAux v fuel r
    | none => 36 :: expandAux v fuel rest
  | fuel + 1, c :: rest => c :: expandAux v fuel rest

/-- Expand `$name` and `${name}`; unknown variables stay as written. -/
def expand (v : Vars) (b : Bytes) : Bytes := expandAux v (b.length + 1) b

/-! ## Redirect targets (`Location`)

A browser reads a `Location` leniently (WHATWG URL): it drops tabs and newlines anywhere, trims
spaces and controls at the ends, treats `\` like `/`, and reads `//host/…` (or `/\host/…`) as
another host. `$request_uri` is the target as the client sent it, so `GET //evil.com/x` with
`return 302 $request_uri;` would send the client to `evil.com`, and `https://$server_name…` in a
server without a name would become `https:////evil.com/x`, which browsers also read as
`evil.com`. `redirectTarget` builds every `Location` routing sends so that neither can happen. -/

/-- `/` or `\` (browsers read both as a path separator). -/
def isSlashB (c : UInt8) : Bool := c == 47 || c == 92

/-- What follows `scheme:` names a host: `//` and then a byte that does not end the authority and
does not leave the host empty (`:`, a port with no host) or start userinfo (`@`). -/
def hasAuthority : Bytes → Bool
  | x :: y :: a :: _ => x == 47 && y == 47 && !authEndB a && a != 58 && a != 64
  | _ => false

/-- Bytes a URL cannot carry (`locByteOk`: a space, a control byte, DEL) percent-encoded, every
other byte kept: `/my file` becomes `/my%20file`, which names the same resource (dropping the
byte, `/myfile`, would name another). -/
def locEncode (e : Bytes) : Bytes :=
  e.flatMap fun c => if locByteOk c then [c] else [37, hexUpper (c.toNat / 16), hexUpper (c.toNat % 16)]

/-- The `Location` for the expanded text `e` (`abs`: the text wrote `scheme://`). Bytes a URL
cannot carry are percent-encoded (`locEncode`). A value starting with `/` or `\` gets exactly one
`/` (`//evil.com/x` becomes `/evil.com/x`: a path on this server). A value with a scheme is kept
only when `abs` holds and a non-empty host follows `scheme://` (`hasAuthority`); otherwise it
becomes the path after its slashes (`https:////evil.com/x` → `/evil.com/x`). Any other value (a
relative path such as `next`) is kept. -/
def redirectLocation (abs : Bool) (e : Bytes) : Bytes :=
  match locEncode e with
  | [] => []
  | c :: rest =>
    if isSlashB c then 47 :: rest.dropWhile isSlashB
    else match splitScheme (c :: rest) with
      | some (_, r) => if abs && hasAuthority r then c :: rest else 47 :: r.dropWhile isSlashB
      | none => c :: rest

/-- Bytes a value must not put into a URL's authority: those that end it (`/ \ ? #`) and `@`
(which would make what precedes it userinfo). -/
def authBad (c : UInt8) : Bool := authEndB c || c == 64

/-- The expanded authority with `authBad` bytes percent-encoded: a variable's value (`$host`) can
neither end the host early nor turn it into userinfo. -/
def authEncode (b : Bytes) : Bytes :=
  b.flatMap fun c => if authBad c then [37, hexUpper (c.toNat / 16), hexUpper (c.toNat % 16)] else [c]

/-- What follows the authority, made to start a path, query or fragment: a value that would
continue the host (`@evil.com`, `.evil.com`) gets a `/` in front. -/
def pathStart (e : Bytes) : Bytes :=
  match e with
  | [] => []
  | c :: _ => if authEndB c then e else 47 :: e

/-- The scheme `$scheme` stands for in a redirect: `https` on TLS, else `http`. -/
def schemeOf (v : Vars) : Bytes := if v.scheme == b!"https" then b!"https" else b!"http"

/-- A decoded path put into a URL: `%`, `?`, `#` and `\` percent-encoded, so that the URL names
the path it came from (`/a%3Fb` is decoded to `/a?b`, which a URL would read as `/a` with a query;
`/a%2541` to `/a%41`, which a URL would read as `/aA`; a browser reads `\` as `/`). -/
def uriEsc (b : Bytes) : Bytes :=
  b.flatMap fun c =>
    if c == 37 || c == 63 || c == 35 || c == 92 then [37, hexUpper (c.toNat / 16), hexUpper (c.toNat % 16)]
    else [c]

/-- The variables a redirect text is expanded with: the decoded ones (`$uri`, `$document_uri`,
the regex captures `$1` … `$9`) escaped by `uriEsc`; every other variable as it is (`$request_uri`
and `$args` are already as the client sent them). -/
def redirectVars (v : Vars) : Vars := { v with uri := uriEsc v.uri, caps := v.caps.map uriEsc }

/-- The `Location` of `return code text` (a redirect code). A text that writes `scheme://`
(`schemePrefix`) is put together from its parts: the scheme, the authority text (`authText`)
expanded and `authEncode`d, and the rest expanded and made to start a path (`pathStart`); so the
host is the one the text writes (or `$host`'s value) whatever the request. Any other text is
expanded and can only be a path or a relative reference. Both are expanded with `redirectVars`
and go through `redirectLocation`. -/
def redirectTarget (v : Vars) (t : Bytes) : Bytes :=
  match schemePrefix t with
  | some (sch, rest) =>
    redirectLocation true (sch.getD (schemeOf v) ++ b!"://" ++
      authEncode (expand (redirectVars v) (authText rest).1) ++
      pathStart (expand (redirectVars v) (authText rest).2))
  | none => redirectLocation false (expand (redirectVars v) t)

/-! ## Actions and stat programs -/

/-- What `stat` reports about a path. -/
inductive Kind where
  | file (size : Nat) (mtime : Int)
  | dir
  deriving Repr, DecidableEq, Inhabited

inductive Action where
  | file (path : Bytes) (size : Nat) (mtime : Int)
  | autoindex (path : Bytes)
  | redirect (code : Nat) (location : Bytes)
  /-- `return code text` -/
  | text (code : Nat) (body : Bytes)
  | error (code : Nat)
  /-- `return 444`: close the connection without answering -/
  | close
  /-- re-run routing on this path (index files, `try_files` fallback). The path is already
  normalised and is not decoded again; `query`, when present, replaces the query string. -/
  | internal (np : NPath) (query : Option Bytes)
  | proxy (up : Upstream) (uri : Bytes)
  deriving Repr, Inhabited, DecidableEq

/-- Does the action hand out content: a file, a directory listing, or an upstream's answer? -/
def Action.isContent : Action → Bool
  | .file .. | .autoindex _ | .proxy .. => true
  | _ => false

inductive Step where
  | done (a : Action)
  | stat (path : Bytes) (k : Option Kind → Step)
  deriving Inhabited

/-- Run a stat program against an oracle. -/
def Step.run (o : Bytes → Option Kind) : Step → Action
  | .done a => a
  | .stat p k => (k (o p)).run o

/-! ## File-system mapping -/

def joinSegs (segs : List Bytes) : Bytes := segs.flatMap (47 :: ·)

def dropTrailingSlash (b : Bytes) : Bytes :=
  if b.getLast? == some 47 && b.length > 1 then b.dropLast else b

def defaultRoot : Bytes := b!"html"

/-- nginx serves an `alias` followed by the rest of the URI as written. When the alias has no
trailing `/` and the rest is not empty and does not start with `/`, that path continues the
alias's last name and leaves its folder: `location /img { alias /srv/img; }` would serve
`/img.bak/secret` from `/srv/img.bak/secret` and `/imgx/a` from `/srv/imgx/a`, and
`location /img/ { alias /srv/img; }` would serve `/img/a` from `/srv/imga`. leannginx answers 404
for these URIs instead (`fsTarget`), so every file it serves under an alias is inside the alias's
folder, and `nginx -t` warns about such an alias (`aliasWarnings`). -/
def aliasLeaves (a rem : Bytes) : Bool :=
  a.getLast? != some 47 && !rem.isEmpty && rem.head? != some 47

/-- Directory a location serves from and the safe segments below it. With `alias`, the path is the
alias followed by the rest of the URI after the location's prefix, as in nginx, except that a rest
which would continue the alias's last name (`aliasLeaves`) has no file: every path stays in the
alias's folder. -/
def fsTarget (l : Location) (eff : Settings) (np : NPath) : Option (Bytes × List Bytes) :=
  match l.alias with
  | some a =>
    let rem := np.uri.drop l.uri.length
    if aliasLeaves a rem then none
    else do
      let segs ← normSegs (splitOnByte 47 rem) []
      pure (dropTrailingSlash a, segs)
  | none => some (dropTrailingSlash (eff.root.getD defaultRoot), np.segs)

def redirectCodes : List Nat := [301, 302, 303, 307, 308]

def retAction (v : Vars) : Nat × Option Bytes → Action
  | (444, _) => .close
  | (c, some t) => if redirectCodes.contains c then .redirect c (redirectTarget v t) else .text c (expand v t)
  | (c, none) => .error c

def withQuery (uri : Bytes) (q : Option Bytes) : Bytes :=
  match q with
  | some q => uri ++ [63] ++ q
  | none => uri

/-- The `Location` of the redirect for a directory requested without its trailing slash: the
path plus `/`, percent-encoded, plus the query, through `redirectLocation` (for every path that
`normalizePath` gives and a query of target bytes this changes nothing: `dirRedirect_plain`). -/
def dirRedirect (np : NPath) (q : Option Bytes) : Bytes :=
  redirectLocation false (withQuery (percentEncode (np.uri ++ [47])) q)

/-- Target of an internal redirect that is written as a URI (the `try_files` fallback, an
`error_page`): the query is split off at the first `?` and the path is normalised as it stands.
It is not percent-decoded: like nginx, an internal redirect takes its path literally. Bytes a
request target may not carry are percent-encoded in the query (`encodeTargetBytes`), so a query
built from a decoded `$uri` cannot put CR, LF or a space into a proxied request line (nginx
copies it as it is). -/
def internalTarget (u : Bytes) : Option (NPath × Option Bytes) :=
  match splitTarget u with
  | (p, q) => (normalizeDecoded p).map (·, q.map encodeTargetBytes)

/-- An absolute `index` name: an internal redirect to it, the request's query kept; a name that
does not normalise (`nginx -t` refuses one) is a 500. -/
def absIndex (idx : Bytes) : Step :=
  match normalizeDecoded idx with
  | some np => .done (.internal np none)
  | none => .done (.error 500)

/-- Directory request: first existing index file (internal redirect), else autoindex/403/404.
The redirect goes to the directory's own segments plus the index name, so the file routed next
is the one that was just found: nothing is re-parsed, decoded or split at `?`.
An absolute name (`index /index.html;`) is, as in nginx, an internal redirect to that path with
the request's query, made when the list reaches it and without a `stat` (`absIndex`): routing
starts again there, so that location's access rules and `auth_basic` apply.
As in nginx (`ngx_http_index_test_dir`), a relative name that is not a file makes the directory
itself be checked: if it is not a directory the answer is 404 there, before any later name
(an absolute one included) is tried. -/
def serveDir (eff : Settings) (np : NPath) (base : Bytes) (segs : List Bytes) : List Bytes → Step
  | idx :: rest =>
    if segOk idx then
      .stat (base ++ joinSegs (segs ++ [idx])) fun
        | some (.file _ _) => .done (.internal { segs := np.segs ++ [idx], dir := false } none)
        | _ => .stat (base ++ joinSegs segs) fun
          | some .dir => serveDir eff np base segs rest
          | _ => .done (.error 404)
    else if idx.head? == some 47 then absIndex idx
    else serveDir eff np base segs rest
  | [] =>
    .stat (base ++ joinSegs segs) fun
      | some .dir => .done (if eff.autoindex.getD false then .autoindex (base ++ joinSegs segs) else .error 403)
      | _ => .done (.error 404)

def serveStatic (l : Location) (eff : Settings) (np : NPath) (query : Option Bytes) : Step :=
  match fsTarget l eff np with
  | none => .done (.error 404)
  | some (base, segs) =>
    if np.dir then serveDir eff np base segs (eff.index.getD [b!"index.html"])
    else
      .stat (base ++ joinSegs segs) fun
        | some (.file size mtime) => .done (.file (base ++ joinSegs segs) size mtime)
        | some .dir => .done (.redirect 301 (dirRedirect np query))
        | none => .done (.error 404)

/-- The status of a `try_files … =code` fallback: the code when it is an error status (400–599)
other than 401 (which must carry a challenge; `nginx -t` refuses `=401`, `checkTryFiles`);
anything else (not a number, or a status that is not an error, e.g. `=200` or `=301`, which would
go out without a body or a `Location`) is a configuration error and answers 500, as nginx does
for a code it cannot parse. -/
def tryFilesCode (c : Bytes) : Nat :=
  match parseNat? c with
  | some n => if 400 ≤ n && n ≤ 599 && n != 401 then n else 500
  | none => 500

/-- `try_files a b … last`: the first of `a b …` that exists, else `last` (`=code` or a URI).
Entries are paths, not request targets: after variable expansion they are used as they stand
(`normalizeDecoded`), never percent-decoded. `$uri` therefore names exactly the path the
location was selected on (`tryFiles_uri_serves_request_file` in `Spec.lean`). A fallback URI
that does not normalise is a 500.

`own np` says whether the path `np` belongs to this location (selects it). A file or directory
found for an entry that belongs to another location is not served here: routing continues with an
internal redirect to it, so that location's rules, `auth_basic` and `allow`/`deny` among them,
decide. When that location is `guarded` (`auth_basic` on, or `allow`/`deny` refusing this client,
`guardedLoc`), the redirect is made without `stat`ing the path, so its existence does not leak. nginx would
serve it under the current location; with an entry built from client input
(`try_files /q/$args.html`, `GET /?../admin/x`) that serves another location's files without its
access check. Here a file is only ever served for a path of the location whose access check passed
(`routeAuth_file_authorized`). -/
def tryFiles (l : Location) (eff : Settings) (v : Vars) (query : Option Bytes)
    (own : NPath → Bool) (guarded : NPath → Bool) : List Bytes → Step
  | [] => .done (.error 404)
  | [last] =>
    let e := expand v last
    if e.head? == some 61 then .done (.error (tryFilesCode (e.drop 1)))
    else match internalTarget e with
      | some (np, q) => .done (.internal np q)
      | none => .done (.error 500)
  | item :: rest =>
    let e := expand v item
    match normalizeDecoded e with
    | none => tryFiles l eff v query own guarded rest
    | some np =>
      match fsTarget l eff np with
      | none => tryFiles l eff v query own guarded rest
      | some (base, segs) =>
        -- A path that selects a *different*, password-protected location hands off to it without a
        -- `stat`, so whether that location's file exists never shows in this location's answer (no
        -- existence oracle across `auth_basic`). An unprotected cross-location path keeps the normal
        -- stat-then-fallthrough, so a catalog like `try_files /q/$args.html /index.html` still works.
        if guarded np then .done (.internal np none)
        else
          .stat (base ++ joinSegs segs) fun
            | some (.file size mtime) =>
              if np.dir then tryFiles l eff v query own guarded rest
              else if own np then .done (.file (base ++ joinSegs segs) size mtime)
              else .done (.internal np none)
            | some .dir =>
              if np.dir then
                if own np then serveDir eff np base segs (eff.index.getD [b!"index.html"])
                else .done (.internal np none)
              else tryFiles l eff v query own guarded rest
            | none => tryFiles l eff v query own guarded rest

/-- The implicit location used when no `location` matches. -/
def defaultLocation : Location := { kind := .pre, uri := b!"/" }

def effective (h : HttpConf) (sv : Server) (l : Location) : Settings :=
  l.s.merge (sv.s.merge h.s)

/-- `allow`/`deny` refuse client `c` under settings `eff`: the first rule of the effective list
that matches says `deny` (no list, or no matching rule: not refused). -/
def accessDenied (eff : Settings) (c : ClientAddr) : Bool := !accessAllowed (eff.access.getD []) c

/-- A location another location's `try_files` must not look into: it has `auth_basic` on, or its
`allow`/`deny` refuse this client. -/
def guardedLoc (eff : Settings) (c : ClientAddr) : Bool :=
  (match eff.authBasic with | some (some _) => true | _ => false) || accessDenied eff c

/-- No segment of the path `p` (split at `/`) is one some servers read as `.` or `..`
(`proxyAmbiguous`: `.`, `..`, `..;x`, a backslash), neither as sent nor once percent-decoded. -/
def proxyPathOk (p : Bytes) : Bool :=
  (splitOnByte 47 p).all (fun s => !proxyAmbiguous s) &&
  (match percentDecode p with
   | some d => (splitOnByte 47 d).all (fun s => !proxyAmbiguous s)
   | none => false)

/-- Forward to `up` with path `p`. With a URI part (`proxy_pass http://up/public/;`) the path is
the URI part followed by the rest of the routed path after the location's prefix; joining them can
make a dot segment that was not in the routed path (`location /public` and `/public../admin`
give `/public/../admin`, nginx forwards it as is). Such a path is refused with 400, so the upstream
never gets a path that climbs out of the URI part (`route_proxy_uri_confined`).

The target forwarded is at most `maxTarget` bytes, the longest target the server itself reads
(RFC 9110 §2.3: a recipient must read the lengths it generates). Strict percent-encoding can make
the routed path up to three times longer than the client's target; a longer target is refused
with 414 instead of being sent (nginx forwards it). -/
def proxyTo (up : Upstream) (p : Bytes) (q : Option Bytes) : Action :=
  if up.uri.isNone || proxyPathOk p then
    if (withQuery p q).length ≤ maxTarget then .proxy up (withQuery p q) else .error 414
  else .error 400

theorem proxyTo_eq (up : Upstream) (p : Bytes) (q : Option Bytes) (a : Action) :
    proxyTo up p q = a ↔
      ((up.uri.isNone || proxyPathOk p) = true ∧ (withQuery p q).length ≤ maxTarget ∧
        a = .proxy up (withQuery p q)) ∨
      ((up.uri.isNone || proxyPathOk p) = true ∧ maxTarget < (withQuery p q).length ∧ a = .error 414) ∨
      ((up.uri.isNone || proxyPathOk p) = false ∧ a = .error 400) := by
  unfold proxyTo
  by_cases h : (up.uri.isNone || proxyPathOk p) = true
  · by_cases hl : (withQuery p q).length ≤ maxTarget
    · simp only [h, hl, ↓reduceIte, true_and, Bool.true_eq_false, false_and, or_false]
      constructor
      · intro e; exact Or.inl e.symm
      · rintro (e | ⟨h', _⟩)
        · exact e.symm
        · omega
    · simp only [h, hl, ↓reduceIte, true_and, Bool.true_eq_false, false_and, or_false, false_or]
      constructor
      · intro e; exact ⟨by omega, e.symm⟩
      · rintro ⟨_, e⟩; exact e.symm
  · have h' : (up.uri.isNone || proxyPathOk p) = false := Bool.eq_false_iff.mpr h
    simp only [h', Bool.false_eq_true, ↓reduceIte, false_and, false_or, true_and]
    constructor
    · intro e; exact e.symm
    · intro e; exact e.symm

/-- A forward made by `proxyTo` is to `up`, with the target `withQuery p q`, which is at most
`maxTarget` bytes, and only when the path passed `proxyPathOk` (or there is no URI part). -/
theorem proxyTo_proxy {up up' : Upstream} {p t : Bytes} {q : Option Bytes}
    (h : proxyTo up p q = .proxy up' t) :
    up = up' ∧ withQuery p q = t ∧ (up.uri.isNone || proxyPathOk p) = true ∧
      (withQuery p q).length ≤ maxTarget := by
  rcases (proxyTo_eq up p q _).mp h with ⟨h1, h2, h3⟩ | ⟨_, _, h3⟩ | ⟨_, h3⟩
  · simp only [Action.proxy.injEq] at h3
    obtain ⟨rfl, rfl⟩ := h3
    exact ⟨rfl, rfl, h1, h2⟩
  · cases h3
  · cases h3

/-- The regex captures of location `l` for the routed path `uri`, by group number: computed only
when the location uses them (`locUsesCaps`), by the capture machine `capMatch`, which returns
PCRE's first match (`capMatch_eq_pcreFirst`). An unset group is empty, as in nginx. -/
def locCaps (l : Location) (uri : Bytes) : List Bytes :=
  if locUsesCaps l then
    match capProgOf l with
    | some P =>
      match capMatch P uri with
      | some c => capTexts uri c
      | none => []
    | none => []
  else []

/-- Route a request whose path normalised to `np`. -/
def route (h : HttpConf) (sv : Server) (req : Request) (v : Vars) (np : NPath) : Step :=
  match sv.ret with
  | some r => .done (retAction v r)
  | none =>
    let l := (selectLocation sv.locations np.uri).getD defaultLocation
    let eff := effective h sv l
    match l.ret, l.proxy with
    | some r, _ => .done (retAction v r)
    | none, some up =>
      -- The upstream gets the path that was routed, decoded once and normalised, re-encoded
      -- strictly (nginx forwards the client's raw path, so `/admin/..%2Fapi/x` is routed as
      -- `/api/x` and reaches an upstream that does not decode `%2F` as `/admin/…`).
      -- TRACE is refused (405), as nginx does: it is never forwarded, so the `Max-Forwards` rule
      -- for TRACE (RFC 9110 §7.6.2) holds vacuously, and a TRACE cannot echo the request
      -- (cookies, credentials) back (cross-site tracing).
      if req.method == b!"TRACE" then .done (.error 405) else
      if np.segs.any proxyAmbiguous then .done (.error 400) else
      -- With regex captures (`proxy_pass http://up/x/$1`) the rest is the expanded `capTail`
      -- (the captures are parts of the routed path), encoded the same way.
      let uri := match up.uri with
        | some u => percentEncode u ++ percentEncodeStrict (match up.capTail with
            | some t => expand v t
            | none => np.uri.drop l.uri.length)
        | none => percentEncodeStrict np.uri
      .done (proxyTo up uri req.query)
    | none, none =>
      -- RFC 9110 §9.1: a method the server knows but does not allow here is 405; one it does not
      -- know is 501 (nginx answers 405 or 400).
      if !(req.method == b!"GET" || req.method == b!"HEAD") then
        .done (.error (if knownMethod req.method then 405 else 501))
      else match l.tryFiles with
        | some items =>
          tryFiles l eff v req.query (fun p => (selectLocation sv.locations p.uri).getD defaultLocation == l)
            (fun p => let l' := (selectLocation sv.locations p.uri).getD defaultLocation
                      !(l' == l) && guardedLoc (effective h sv l') v.client) items
        | none => serveStatic l eff np req.query

end LeanNginx
