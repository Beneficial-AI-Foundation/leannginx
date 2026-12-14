import LeanNginx.Bytes
import LeanNginx.Config
import LeanNginx.Prefix
import LeanNginx.Regex
import LeanNginx.Route
/-!
# Vocabulary of `LeanNginx.SpecConfigText`

Definitions the requirements and specs are stated in, moved unchanged from
`SRC/LEAN/PROOFS/LeanNginx/SpecConfigText.lean` (which imports this module and proves
their properties). Definitions only: SPECS imports CODE and nothing from PROOFS.
-/

namespace LeanNginx.Spec
open LeanNginx

/-- The value the text of a block gives the single-valued directive named `n`: the first argument
of its first `n` directive. -/
def argOf (n : Bytes) (body : List Directive) : Option Bytes :=
  (body.find? (·.name == n)).bind (·.args.head?)

/-- The head of a `location` directive as the nginx documentation describes it:
`location [ = | ~ | ~* | ^~ ] uri`. No modifier: a prefix location (`@name` locations are not
supported); `=`: exact; `^~`: prefix that stops the regex search; `~`/`~*`: a regular expression,
case-sensitive or not, compiled by `compileRegex` (whose meaning R6 states). -/
def LocHeadText (args : List Bytes) (kind : LocKind) (uri : Bytes) : Prop :=
  (∃ u, args = [u] ∧ u.head? ≠ some 64 ∧ kind = .pre ∧ uri = u) ∨
  (∃ u, args = [b!"=", u] ∧ kind = .exact ∧ uri = u) ∨
  (∃ u, args = [b!"^~", u] ∧ kind = .noRegex ∧ uri = u) ∨
  (∃ u re, args = [b!"~", u] ∧ compileRegex false u = .ok re ∧ kind = .regex re ∧ uri = u) ∨
  (∃ u re, args = [b!"~*", u] ∧ compileRegex true u = .ok re ∧ kind = .regex re ∧ uri = u)

/-- A location's modifier as written (`""` for a plain prefix; `~` for both regex forms). -/
def kindTag : LocKind → Bytes
  | .exact => b!"=" | .noRegex => b!"^~" | .pre => b!"" | .regex _ => b!"~"

/-- `~/src/hackme-click/conf/nginx.conf` as deployed: `__HOST__` replaced by `hackme.click`, the
`#SSL` lines enabled, comments dropped, and its `include mime.types` left out (the IO layer
expands it into a `types` block). -/
def hackmeConf : Bytes := b!"worker_processes 1;
events { worker_connections 1024; }
http {
  default_type application/octet-stream;
  access_log logs/access.log;
  keepalive_timeout 65;
  client_max_body_size 64k;
  gzip on;
  gzip_types text/css text/plain application/javascript application/json image/svg+xml;
  gzip_vary on;
  server {
    listen 80;
    listen 443 ssl;
    ssl_certificate certs/fullchain.pem;
    ssl_certificate_key certs/privkey.pem;
    server_name hackme.click;
    root html;
    index index.html;
    add_header X-Content-Type-Options \"nosniff\";
    add_header X-Frame-Options \"DENY\";
    add_header Referrer-Policy \"no-referrer\";
    add_header Content-Security-Policy \"default-src 'self'; img-src 'self' data:; style-src 'self'; script-src 'none'; frame-ancestors 'none'; base-uri 'none'; form-action 'none'\";
    location = / { try_files /q/$args.html /index.html; }
    location ^~ /vault/ { auth_basic \"vault\"; auth_basic_user_file htpasswd-vault; }
    location ^~ /staff/ { auth_basic \"staff\"; auth_basic_user_file htpasswd-staff; try_files $uri $uri.html =404; }
    location /files/ { autoindex on; }
    location /docs/ { alias docs/; }
    location ~* \\.(png|svg|ico)$ { add_header Cache-Control \"public, max-age=86400\"; }
    location = /health { default_type text/plain; return 200 \"ok\\n\"; }
    location /.well-known/acme-challenge/ { default_type text/plain; }
    error_page 404 /404.html;
  }
  server {
    listen 80;
    listen 443 ssl;
    ssl_certificate certs/fullchain.pem;
    ssl_certificate_key certs/privkey.pem;
    server_name other.hackme.click;
    return 404;
  }
}"

/-- What a request's answer depends on, per location: modifier, URI, effective `auth_basic`, user
file and `root`, and `alias`. -/
structure LocView where
  tag : Bytes
  uri : Bytes
  auth : Option (Option Bytes)
  userFile : Option Bytes
  root : Option Bytes
  alias : Option Bytes
  deriving DecidableEq

/-- Per server: names, ports (with TLS or not), server-level `return`, locations. -/
structure ServerView where
  names : List Bytes
  ports : List (Nat × Bool)
  ret : Option (Nat × Option Bytes)
  locs : List LocView
  deriving DecidableEq

/-- The view of the configuration the server runs with prefix `pfx`. -/
def serverView (pfx : Bytes) (c : Config) : List ServerView :=
  let c' := absolutize pfx c
  c'.http.servers.map fun sv => ⟨sv.names, sv.listens.map (fun l => (l.port, l.ssl)), sv.ret,
    sv.locations.map fun l => ⟨kindTag l.kind, l.uri, (effective c'.http sv l).authBasic,
      (effective c'.http sv l).authUserFile, (effective c'.http sv l).root, l.alias⟩⟩

end LeanNginx.Spec
