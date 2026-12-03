import SPEC.LeanNginxSpec.Vocabulary

/-!
# Security: Path traversal

Path traversal: a request can only reach files inside the directory the configuration serves,
however its path is written.
-/

set_option linter.unusedVariables false

namespace LeanNginxSpec
open LeanNginx LeanNginx.Proofs

/--PRIMARY SPEC
For every configuration, every request whose path the server accepts and every state of the disk,
each file the server sends and each directory it lists lies inside the directory of the location
handling the request (its alias, else its root), reached only through plain name parts. This
includes nginx's own alias 'off-by-slash' hole ('GET /img../secret').

**R7. No path traversal.** For every configuration, request and file-system state, every path
the server serves or lists is the chosen location's directory (`alias`, else `root`) followed by
safe segments. This includes nginx's own `alias` off-by-slash traversal
(`location /img { alias /data/img/; }` with `GET /img../secret`).
Source: CWE-22; nginx `root`, `alias`. primary-spec -/
def R7_no_traversal : Prop :=
  ∀ (h : HttpConf) (sv : Server) (req : Request) (v : Vars) (raw : Bytes) (np : NPath)
    (hn : normalizePath raw = some np) (o : Bytes → Option Kind),
    let l := (selectLocation sv.locations np.uri).getD defaultLocation
    ((route h sv req v np).run o).Touches (Under (baseOf l (effective h sv l)))

/--PRIMARY SPEC
A requested path is decoded exactly once (so '%2561' becomes '%61', never 'a') and then cleaned
into plain name parts: no empty part, no '.' or '..', no slash or zero byte inside a part. The
cleaned path starts with exactly one '/', cleaning it again changes nothing, and a path made of
plain name parts, encoded the way the server writes it, cleans back to exactly those parts.

**R3. A request path is decoded exactly once, then normalised into safe segments.** The path
is percent-decoded once and never again (RFC 3986 §2.4; decoding twice turned `/%2561dmin` into
`/admin` behind the back of the location that was checked). The result has no empty, `.`, `..`,
slash or NUL segment. Its `$uri` reads back as the same path, and starts with exactly one `/`
(so `$uri` in a `Location` header can never become `//other-host`). Normalisation is faithful:
a path of safe segments, percent-encoded as the server writes it, normalises back to exactly
those segments (so `normalizePath` cannot, say, map everything to `/`).
Source: RFC 3986 §2.4, §5.2.4; nginx `$uri`. primary-spec -/
def R3_path_normalisation : Prop :=
    (∀ (raw : Bytes) (np : NPath), normalizePath raw = some np →
      (∃ d, percentDecode raw = some d ∧ normalizeDecoded d = some np) ∧
      (∀ s ∈ np.segs, Safe s) ∧
      normalizeDecoded np.uri = some np ∧
      (np.uri.head? = some 47 ∧ np.uri.tail.head? ≠ some 47)) ∧
    (∀ segs : List Bytes, (∀ s ∈ segs, Safe s) → segs ≠ [] →
      normalizePath (percentEncode (joinSegs segs)) = some { segs := segs, dir := false })

/--PRIMARY SPEC
When the server internally redirects a request (to an index file or a try_files fallback), the new
path is again made of plain name parts, and serving it, with any method, query and variables, again
only looks inside the directory of the location chosen for it. The query of a redirect target
written in the configuration contains no control characters or spaces.

**R13. Internal redirects stay inside the same guarantees.** When routing ends in an internal
redirect (an index file, a `try_files` fallback), the new path is made of safe segments again,
and routing it (with any method, query and variables) is again confined to the directory of the
location chosen for it. A written redirect target (`try_files` fallback, `error_page`) is not
decoded, and its query is made of request-target bytes.
Source: nginx `index`, `try_files`, `error_page`; RFC 3986 §2.4. -/
def R13_internal_redirects : Prop :=
  ∀ (h : HttpConf) (sv : Server) (req req' : Request) (v v' : Vars) (raw : Bytes) (np : NPath)
    (hn : normalizePath raw = some np) (o : Bytes → Option Kind) (np' : NPath) (q : Option Bytes)
    (hr : (route h sv req v np).run o = .internal np' q),
    (∀ s ∈ np'.segs, Safe s) ∧
    (let l := (selectLocation sv.locations np'.uri).getD defaultLocation
     (route h sv req' v' np').Confined (Under (baseOf l (effective h sv l)))) ∧
    (∀ u np₂ q₂, internalTarget u = some (np₂, some q₂) → ∀ c ∈ q₂, targetByteOk c = true)

end LeanNginxSpec
