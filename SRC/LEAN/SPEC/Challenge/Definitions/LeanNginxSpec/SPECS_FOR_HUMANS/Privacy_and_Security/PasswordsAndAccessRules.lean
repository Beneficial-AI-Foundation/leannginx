import LeanNginxSpec.SECONDARY_SPECS.PasswordsAndAccessRules
/-!
# Privacy & Security: Passwords and allow/deny rules

Primary specs: each is a plain-English statement followed by the `def … : Prop` that it
summarises. Each is the conjunction of secondary specs (`SECONDARY_SPECS/`), which state
the requirements of `SRC/LEAN/PROOFS/LeanNginx/Requirements.lean` in full, with the details.
The proofs are in `SRC/LEAN/PROOFS/LeanNginxProofs/PrivacyAndSecurity/PasswordsAndAccessRules.lean`, under the same names.

Assumptions (the same for every spec; see "Assumptions" in `README.md` and "Outside this
contract" in `SRC/LEAN/PROOFS/LeanNginx/Requirements.lean`): the proofs are about the server's Lean
code. The operating system's network, file and clock calls are assumed to do what the server's
model of them says, and LeanTLS's socket code what LeanTLS's model says. Trusted as well: the Lean
kernel, the Lean and C compilers, the Lean runtime and libuv, the C in `SRC/NATIVE/reuseport.c`,
LeanTLS (its own proofs and trusted base) and lean-zip (whose C primitives the server runs). Where
a spec rests on more than this, its text says so.
-/

namespace LeanNginxSpec

/--PRIMARY SPEC
A file, a folder listing or an answer fetched from another server is handed out only if the
password check of the location it comes from let the request through, also across index files,
try_files and error_page (the request is routed at most 10 times, so 9 internal redirects are
followed; the 10th is answered with error 500). A file is always sent
from the location its own path selects, with that location's settings, and every path the server
looks at is inside a folder its configuration serves.
-/
def protected_content_needs_the_password : Prop :=
  R14_file_authorized ∧
  R29_end_to_end

/--PRIMARY SPEC
In nginx a regex location can take requests under a plain (not '^~') prefix location and answer
them without that location's password or allow/deny rules; 'nginx -t' warns about every such
pair. When it prints no such warning, every request under a plain prefix location is answered by
that location, by a longer one written under it, or by a regex location that refuses everyone
the prefix location refuses; when the prefix location has a password or allow/deny rules, that
regex location has no return (a return answers before the password check, as in nginx, so
'nginx -t' warns about a regex location with a return as well).
-/
def regex_locations_cannot_quietly_skip_a_protected_prefix : Prop :=
  R15_content_authorized

/--PRIMARY SPEC
A login is accepted exactly when the password file's first line for that user name holds a
SHA-256-crypt ('$5$') hash that the password matches, computed as Drepper's SHA-256-crypt
specification describes it for every password, salt and number of rounds (written out step by
step in Lean); any other kind of hash, or one outside the
standard limits, lets nobody in, and passwords longer than 511 bytes are refused. Every check
does the same counted work (hash rounds, lines visited, bytes compared) whatever the user name,
and whatever the password up to 64 bytes, so the work does not depend on whether the user
exists; how long each counted step takes on the machine is assumed, not proved.
-/
def passwords_are_checked_as_nginx_does_with_the_same_work_for_every_user : Prop :=
  R16_basic_auth ∧
  R60_auth_cost

/--PRIMARY SPEC
allow and deny rules decide by the first rule that matches the client, as in nginx. Unless a
return answers first or a request limit refuses first (as in nginx), a client the location
refuses gets the 403 answer, or the page error_page sets for 403. A client refused after an
internal redirect gets 403 as well, or the first error's page when it came there through an
error_page for another error. In every case it gets nothing from a location that refuses it. The address checked is the connection's peer address as the
operating system reports it, which no header such as X-Forwarded-For can change (behind a load
balancer it is the balancer's address).
-/
def allow_and_deny_check_the_connection_address : Prop :=
  R39_access ∧
  R42d_shell_inputs

end LeanNginxSpec
