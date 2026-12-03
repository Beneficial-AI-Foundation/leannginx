import SPEC.LeanNginxSpec.Vocabulary

/-!
# Security: Access control

Access control: who may see what. Password-protected locations (nginx `auth_basic`) hand out
content only after their own password check, end to end, and the password check is nginx's.
-/

set_option linter.unusedVariables false

namespace LeanNginxSpec
open LeanNginx LeanNginx.Proofs

/--PRIMARY SPEC
For every configuration, request, password file and state of the disk, across index files,
try_files fallbacks and error pages (at most 10 steps, after which the answer is 500): a file the
server sends belongs to a location whose password check let the request's login through, and is
sent with that location's settings; any content it hands out (a file, a listing, or a response from
another server) comes from a step whose password check passed; and every file path it looks at lies
inside the directory of a location chosen by a path of plain name parts.

**R29. Access control and confinement hold for the whole answer, across internal redirects
and `error_page`.** `serveRequest` is the answer the server sends: it picks the server, normalises
the path, and follows index files, `try_files` fallbacks and `error_page` targets for at most 10
hops (then a 500, nginx's redirection-cycle limit). For every configuration, request, credential
and file system: a file it answers with is the file of a path in the location that path selects,
whose `auth_basic` let the request's `Authorization` through, and it is sent with that location's
settings (also when it is an `error_page`); any content it hands out (file, listing, proxied
response) is what `routeAuth` gave on some hop whose check passed; and every path it looks at, on
every hop, is under the directory of the location selected by a path of safe segments (R7, R14
and R15 end to end).
Source: nginx `auth_basic`, `index`, `try_files`, `error_page`; CWE-22, CWE-284, CWE-863.
primary-spec -/
def R29_end_to_end : Prop :=
  ∀ (h : HttpConf) (port : Nat) (req : Request) (vars : Server → Vars)
    (users : Bytes → List (Bytes × Bytes)) (o : Bytes → Option Kind),
    (∀ p size mtime eff err,
      (serveRequest h port req vars users).run o = .file p size mtime eff err →
      ∃ sv np', selectServer h.servers port req.host = some sv ∧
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

/--PRIMARY SPEC
If the server sends a file, it is the file of some path that selects the same location that handled
the request, and that location's password check passed for the login the request carried. A
try_files entry naming a file of another location is handed to that location, so its own password
check decides.

**R14. A file is served only as a file of the location whose access check passed.** If the
answer is a file, it is the file of some path that selects the *same* location that handled the
request, and that location's `auth_basic` check passed for the request's credentials. A
`try_files` entry that names another location's file is handed to that location (internal
redirect), so its own check decides.
Source: nginx `auth_basic`; CWE-284, CWE-863. primary-spec -/
def R14_file_authorized : Prop :=
  ∀ (h : HttpConf) (sv : Server) (req : Request) (v : Vars) (np : NPath)
    (users : Bytes → List (Bytes × Bytes)) (authz : Option Bytes) (o : Bytes → Option Kind)
    (p : Bytes) (size : Nat) (mtime : Int)
    (hr : (routeAuth h sv req v np users authz).run o = .file p size mtime),
    let l := (selectLocation sv.locations np.uri).getD defaultLocation
    ∃ np', (selectLocation sv.locations np'.uri).getD defaultLocation = l ∧
      FileOf l (effective h sv l) np' p ∧
      authDenied (effective h sv l) users authz = false

/--PRIMARY SPEC
If the server hands out content (a file, a directory listing, or a response fetched from another
server), the password check of the location that handled the request passed. A configured 'return'
may answer without a password, but never with content.

**R15. No content without access.** If the answer hands out content (a file, a directory
listing or a proxied response), the `auth_basic` check of the location that handled the request
passed. A `return` may answer without credentials, as in nginx, but never with content.
Source: nginx `auth_basic`; CWE-284. -/
def R15_content_authorized : Prop :=
  ∀ (h : HttpConf) (sv : Server) (req : Request) (v : Vars) (np : NPath)
    (users : Bytes → List (Bytes × Bytes)) (authz : Option Bytes) (o : Bytes → Option Kind)
    (hc : ((routeAuth h sv req v np users authz).run o).isContent = true),
    authDenied (effective h sv ((selectLocation sv.locations np.uri).getD defaultLocation))
      users authz = false

/--PRIMARY SPEC
A login is accepted exactly when it decodes to a user name and password, the password file has an
entry for that user with no earlier entry for the same user, and the password matches that entry's
stored hash. A stored SHA-256-crypt hash outside glibc's limits (1,000 to 999,999,999 rounds, a
salt of at most 16 bytes) or one that cannot be read accepts no password; Drepper's published test
example verifies; passwords longer than 511 bytes are refused before any hashing; and for shorter
ones the largest buffer the hashing builds is at most 511 × 511 bytes.

**R16. Credentials are checked against the user file, exactly as nginx does, with bounded
work.** Access is granted *exactly* when the `Authorization` value decodes to a user name and
password, the user file has an entry for that user with no earlier entry for the same user (the
first line wins, as in nginx), and the password verifies against that entry's hash. A stored
SHA-256-crypt hash is used only within glibc's bounds (1000 ≤ rounds ≤ 999,999,999, a salt of at
most 16 bytes); a hash outside them, or one that does not parse, verifies no password (a line
with `rounds=10` lets nobody in). `verifyCrypt` is the real SHA-256-crypt: Drepper's reference
vector (`rounds=1000`) verifies, every block and round evaluated by the kernel. Passwords longer
than `maxPasswordLen` (511) are refused before any hashing, and the SHA-256-crypt work for an
accepted length is bounded (no allocation-based denial of service).
Source: RFC 7617; nginx `auth_basic_user_file`; U. Drepper, "Unix crypt using SHA-256 and
SHA-512"; CWE-287, CWE-400. primary-spec -/
def R16_basic_auth : Prop :=
    (∀ (users : List (Bytes × Bytes)) (authz : Option Bytes), basicOk users authz = true ↔
      ∃ v u p hash pre post, authz = some v ∧ basicCreds v = some (u, p) ∧
        users = pre ++ (u, hash) :: post ∧ (∀ e ∈ pre, e.1 ≠ u) ∧ verifyCrypt hash p = true) ∧
    (∀ (hash : Bytes) (r : Nat) (s e : Bytes), parseCrypt5 hash = some (r, s, e) →
      1000 ≤ r ∧ r ≤ 999999999 ∧ s.length ≤ 16) ∧
    (∀ hash pw : Bytes, parseCrypt5 hash = none → verifyCrypt hash pw = false) ∧
    verifyCrypt b!"$5$rounds=1000$roundstoolow$yfvwcWrQ8l/K0DAWyuPMDNHpIVlTQebY9l/gL972bIC"
      b!"the minimum number is still observed" = true ∧
    (∀ h pw : Bytes, maxPasswordLen < pw.length → verifyCrypt h pw = false) ∧
    (∀ pw : Bytes, pw.length ≤ maxPasswordLen → (repeatB (toBA pw) (toBA pw).size).size ≤ 511 * 511)

end LeanNginxSpec
