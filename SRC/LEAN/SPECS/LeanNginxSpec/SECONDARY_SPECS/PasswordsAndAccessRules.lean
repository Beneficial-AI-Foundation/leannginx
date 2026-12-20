import LeanNginxSpec.Vocabulary
/-!
# Secondary specs: PasswordsAndAccessRules

The requirements these primary specs are made of, each stated in full as a `def … : Prop`
with its requirement text (sentence, details, source). The statements are those of
`SRC/LEAN/PROOFS/LeanNginx/Requirements.lean`; the proof of each spec, under the same name in
`SRC/LEAN/PROOFS/LeanNginxProofs/SECONDARY_SPECS/PasswordsAndAccessRules.lean`, is that theorem, so Lean checks
on every build that the two statements are the same.
-/

set_option linter.unusedVariables false

namespace LeanNginxSpec
open LeanNginx LeanNginx.Proofs
open LeanNginx.Spec (securityNames)
open LeanNginx.Spec (rfcFileAnswer rfcStep3 rfcStep4 rfcStep5)
open LeanNginx.Spec (nginxSelect)
open LeanNginx.Model (Sat World Snap mops clientLink mAccept mLink run Chan Ev Rx)
open LeanNginx.Spec (ConnTrace PlainOnTls Clean txData ProxyTrace ProxyOnTrace reqBytes)
open LeanNginx.Spec (Exchange continueEv rxData tlsPlan closeNotify)
open LeanNginx.Spec (argOf LocHeadText hackmeConf serverView ImfFixdate)
open LeanNginx.Spec (Unsupported)
open LeanNginx.Spec (FieldLineRfc TokenRfc FieldValueRfc TCharRfc FieldVCharRfc)
open LeanNginx.Spec (LimLog FreeLog pauseLog limTransRun)
open LeanNginx.Spec (WRec wireOf appData IsKU linkProg)

/--SECONDARY SPEC
**R14. A file is served only as a file of the location whose access check passed.** If the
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
Source: nginx `auth_basic`; CWE-284, CWE-863.
-/
def R14_file_authorized : Prop :=
  ∀ (h : HttpConf) (sv : Server) (req : Request) (v : Vars) (np : NPath)
     (users : Bytes → List (Bytes × Bytes)) (authz : Option Bytes) (o : Bytes → Option Kind)
     (p : Bytes) (size : Nat) (mtime : Int)
     (hr : (routeAuth h sv req v np users authz).run o = .file p size mtime),
    let l := (selectLocation sv.locations np.uri).getD defaultLocation
    ∃ np', np'.dir = false ∧ (np' = np ∨ ∀ s ∈ np'.segs, Safe s) ∧
      (selectLocation sv.locations np'.uri).getD defaultLocation = l ∧
      FileOf l (effective h sv l) np' p ∧
      authDenied (effective h sv l) users authz = false

/--SECONDARY SPEC
**R15. No content without access, and no regex location silently takes a protected prefix's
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
Source: nginx `auth_basic`, `location`; CWE-284, CWE-863.
-/
def R15_content_authorized : Prop :=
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
              (∃ c, accessDenied (effective cfg.http sv p) c = true) → l.ret = none))))

/--SECONDARY SPEC
**R16. Credentials are checked against the user file as nginx does for `$5$` hashes, with a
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
SHA-512"; CWE-287, CWE-400.
-/
def R16_basic_auth : Prop :=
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
      (authRun users u).1.length ≤ 16 ∧ (authRun users u).2.1 ≤ fileRounds users)

/--SECONDARY SPEC
**R29. Access control and confinement hold for the whole answer, across internal redirects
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
-/
def R29_end_to_end : Prop :=
  ∀ (h : HttpConf) (port : Nat) (req : Request) (vars : Server → Vars)
     (users : Bytes → List (Bytes × Bytes)) (o : Bytes → Option Kind),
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
      ∃ body, cycleFinal c.h = .simple 500 b!"text/html" body [])

/--SECONDARY SPEC
**R39. `allow`/`deny` decide by the first matching rule, and a refused client gets 403 and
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
RFC 9110 §15.5.4; CWE-284.
-/
def R39_access : Prop :=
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
      (∀ n l, r = .v4 n l → l ≤ 32) ∧ (∀ n l, r = .v6 n l → l ≤ 128))

/--SECONDARY SPEC
**R42d. What the shell takes from outside reaches the proofs through named functions.** The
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
CWE-290, CWE-287.
-/
def R42d_shell_inputs : Prop :=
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
        ∃ l ∈ sv.listens, l.port = port ∧ (l.onAddr la port = true ∨ l.onAny port = true))

/--SECONDARY SPEC
**R60. The work of a password check does not depend on the user name or the password.** For
every user file, the check of a request's Basic credentials costs the same for every user name
(known, unknown, or with an unusable hash) and every password of at most 64 bytes: a fixed number
of SHA-256 compressions (`workBound 64 R + 1`, `R` the file's largest `rounds`), one visit of each
entry of the file and 43 compared encoding bytes; between 65 and 511 bytes it depends on the
password's length only. The comparison of the encodings runs 43 steps without an early exit and
is equality, and the check the binary runs decides as `checkRun`. The cost model counts the
operations named; the time each takes on the machine (the compiled SHA-256, the allocator) is
trusted.
Source: CWE-208 (observable timing discrepancy), CWE-203; RFC 7617 §4.
-/
def R60_auth_cost : Prop :=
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
      basicOk users authz = (checkRun users u p).1)

end LeanNginxSpec
