import SPEC.LeanNginxSpec.Vocabulary

/-!
# Correctness: Serving files

Serving files: `root`, `alias` and `try_files` look at exactly the file the request names.
-/

set_option linter.unusedVariables false

namespace LeanNginxSpec
open LeanNginx LeanNginx.Proofs

/--PRIMARY SPEC
In a plain 'root' location (no alias, return, proxy or try_files, and no 'return' in the server), a
GET or HEAD for a file path looks at exactly the root directory followed by the path: it sends that
file if it exists, redirects to the path with a final '/' if it is a directory, and answers 404 Not
Found otherwise.

**R9. With `root`, the file named by the URI is served, and no other.** A GET or HEAD for a
file path in a plain `root` location looks at exactly `root ++ $uri`: it serves that file if it
exists, redirects to `$uri/` if it is a directory, and answers 404 otherwise.
Source: nginx documentation, `root`. -/
def R9_root_serves_named_file : Prop :=
  ∀ (h : HttpConf) (sv : Server) (req : Request) (v : Vars) (raw : Bytes) (np : NPath)
    (hn : normalizePath raw = some np) (o : Bytes → Option Kind) (l : Location)
    (hl : (selectLocation sv.locations np.uri).getD defaultLocation = l) (hsv : sv.ret = none)
    (hret : l.ret = none) (hpx : l.proxy = none) (htf : l.tryFiles = none) (hal : l.alias = none)
    (hm : req.method = b!"GET" ∨ req.method = b!"HEAD") (hd : np.dir = false),
    let root := dropTrailingSlash ((effective h sv l).root.getD defaultRoot)
    (route h sv req v np).run o =
      match o (root ++ np.uri) with
      | some (.file size mtime) => .file (root ++ np.uri) size mtime
      | some .dir => .redirect 301 (withQuery (percentEncode (np.uri ++ [47])) req.query)
      | none => .error 404

/--PRIMARY SPEC
In an 'alias' location ('location /p/ { alias /dir/; }', with or without the final slashes, and no
return, proxy or try_files), a GET or HEAD for '/p/x/y' looks at exactly '/dir/x/y': the location's
prefix is replaced by the alias, and nothing else changes.

**R10. With `alias`, the location prefix is replaced, and nothing else.** For
`location /p/ { alias /dir/; }` (with or without the trailing slashes), a GET or HEAD for
`/p/x/y` looks at exactly `/dir/x/y`.
Source: nginx documentation, `alias`. -/
def R10_alias_replaces_prefix : Prop :=
  ∀ (h : HttpConf) (sv : Server) (req : Request) (v : Vars) (raw : Bytes) (np : NPath)
    (hn : normalizePath raw = some np) (o : Bytes → Option Kind) (l : Location)
    (hl : (selectLocation sv.locations np.uri).getD defaultLocation = l) (hsv : sv.ret = none)
    (hret : l.ret = none) (hpx : l.proxy = none) (htf : l.tryFiles = none) (a : Bytes)
    (hal : l.alias = some a) (hm : req.method = b!"GET" ∨ req.method = b!"HEAD")
    (hd : np.dir = false) (p rest : List Bytes) (hsegs : np.segs = p ++ rest) (hne : rest ≠ [])
    (hpre : l.uri = joinSegs p ∨ l.uri = joinSegs p ++ [47]),
    let file := dropTrailingSlash a ++ joinSegs rest
    (route h sv req v np).run o =
      match o file with
      | some (.file size mtime) => .file file size mtime
      | some .dir => .redirect 301 (withQuery (percentEncode (np.uri ++ [47])) req.query)
      | none => .error 404

/--PRIMARY SPEC
In a 'root' location whose try_files entries before the last one are all '$uri' or '$uri/', the
only file the server can send for an accepted request path (with $uri set to that path) is the root
directory followed by that path: the path on which the location, and its password check, were
chosen.

**R12. `try_files $uri $uri/ …` serves the file the request names.** In a `root` location
whose `try_files` entries before the fallback are `$uri` or `$uri/`, the only file that can be
served is `root ++ $uri` of the request itself: the URI the location (and its access check) was
chosen on. A file is never served for a directory path.
Source: nginx documentation, `try_files`. -/
def R12_try_files_uri : Prop :=
  ∀ (h : HttpConf) (sv : Server) (req : Request) (v : Vars) (raw : Bytes) (np : NPath)
    (hn : normalizePath raw = some np) (hv : v.uri = np.uri) (o : Bytes → Option Kind)
    (l : Location) (hl : (selectLocation sv.locations np.uri).getD defaultLocation = l)
    (hal : l.alias = none) (items : List Bytes) (last : Bytes)
    (htf : l.tryFiles = some (items ++ [last]))
    (hitems : ∀ i ∈ items, i = b!"$uri" ∨ i = b!"$uri/") (path : Bytes) (size : Nat) (mtime : Int)
    (hr : (route h sv req v np).run o = .file path size mtime),
    path = dropTrailingSlash ((effective h sv l).root.getD defaultRoot) ++ np.uri

end LeanNginxSpec
