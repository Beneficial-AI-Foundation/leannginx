import LeanNginx.Spec
/-!
# leannginx: the requirements

This file is the contract. It is short on purpose: a person should be able to read it in an
afternoon and decide whether these are the right promises for a web server that faces the
internet. Everything else in the repository (about 6,000 lines of implementation and proofs) does
not need that reading, because Lean checks it against the statements below on every build.

How to read a requirement:

* **The sentence** says what the server shall do, in plain words, with its source: an RFC
  section, the nginx documentation, or a known attack class (CWE).
* **The Lean statement** says the same thing exactly. It is written out in full here, in terms of
  the pure functions the server runs (`parseRequest`, `normalizePath`, `selectLocation`, `route`,
  `routeAuth`, `renderHead`, `simpleWire`, …), so it can be read without opening `Spec.lean`.
* **The proof** is a theorem of `LeanNginx/Spec.lean` (the specification, with its conformance
  vectors). If a definition changes so that a requirement no longer holds, the build fails here.

Requirements quantify over *every* configuration, request, credential and file-system state
(`o : Bytes → Option Kind` answers each `stat` question; the theorems hold for every answer).

Vocabulary used below (all defined in the code):
`Safe s` – a path segment that is non-empty, not `.`/`..`, without `/` and NUL.
`Under base p` – `p` is `base` followed by `/seg₁/…/segₙ` with every segment `Safe`.
`baseOf l eff` – the directory a location serves from: its `alias`, else its effective `root`.
`FileOf l eff np p` – `p` is the file that path `np` names inside location `l`.
`targetByteOk c` – a byte a request target may carry: no control byte, space or DEL.
`bodyless code` – 1xx, 204 or 304: statuses whose responses never carry content.

## Outside this contract

What these requirements do **not** cover, so that nobody reads more into them than is there:

1. **The IO shell (`Main.lean`).** It is not verified; it moves bytes and asks the pure layer
   for every decision. Those decisions are specified in `LeanNginx/SpecServe.lean` (not yet
   restated here): the loop over internal redirects and `error_page` (`serveRequest`, at most 10
   hops; R14, R15 and R7 end to end in `serveRequest_file_authorized`,
   `serveRequest_content_authorized`, `serveRequest_confined`), request framing (`frame_ready`),
   keep-alive (`keepAfter_spec`), file answers (`filePlan_*`), the proxy's request and response
   heads and body framing (`upstreamFields_host`, `clientFields_cl`, `dechunk_exact`, …) and log
   lines. Left to the shell: socket and file I/O, timeouts (read deadlines, `send_timeout` per
   write call, proxy connect and read timeouts of 60 s), the small-file cache, and reading the
   planned byte range of a file (whose bounds are R20).
2. **The file system is modelled as a function of path bytes.** Symlinks inside a served
   directory are followed; a file can change between the `stat` and the read. On a
   case-insensitive file system the shell enforces exact names below configured `root`/`alias`
   directories only, not below the implicit default root `html`.
3. **Header values from outside the pure layer:** the `Date` value (the shell's clock) and the
   values of relayed upstream fields. A proxied response carries the upstream's fields except
   hop-by-hop, framing and hidden ones (`relayable_spec`); their values are only cleaned by
   `renderHead` (R18), not checked against their meaning.
4. **Not implemented, and not claimed:** `If-Match`/`If-Unmodified-Since` (412),
   `client_max_body_size` inside `server`/`location` (only the `http` value is enforced),
   trailing
   wildcard and regex server names (refused by `nginx -t`), listen-address based server
   selection (port only), regex captures.
5. **Regex.** R6 proves the matcher exact for the compiled regex (`Re`). The translation from
   nginx/PCRE syntax to `Re` is checked by vectors (`vector_regex*`), not by a theorem against a
   PCRE semantics; unsupported syntax is refused rather than guessed. The bound on matching work
   (canonical alternatives, finitely many derivatives) is argued in comments, not proved.
6. **Configuration completeness.** `nginx -t` refuses directives that would change security
   silently (`securityRejected` in `Config.lean`); there is no theorem that every accepted
   directive is honoured.
7. **Trusted base:** the Lean kernel and compiler, the C shim `c/reuseport.c`, libuv, and the
   LeanTLS and lean-zip libraries (their own specs apply). The axiom audit
   (`LeanNginx/Audit.lean`) shows that every theorem rests only on `propext`, `Classical.choice`
   and `Quot.sound` (plus lean-zip's `bv_decide` axioms for R22's round trip).
-/

namespace LeanNginx.Requirements
open LeanNginx LeanNginx.Proofs

/-! ## Requests (RFC 9112) -/

/-- **R1. A request is accepted only if it is well-formed and its body boundary is unambiguous.**
The method is a token, the version is HTTP/1.0 or 1.1, every field name is a token and every value
is made of legal field bytes. A request with `Transfer-Encoding` is refused (411), and every
`Content-Length` it carries states the length the server uses, so a front proxy and this server
cannot disagree about where the request ends (request smuggling, CWE-444).
Source: RFC 9112 §2–§6.3. primary-spec -/
theorem R1_request_head (head : Bytes) (r : Request) (h : parseRequest head = .ok r) :
    isToken r.method = true ∧ r.minor ≤ 1 ∧
    (∀ f ∈ r.headers, isToken f.1 = true ∧ validValue f.2 = true) ∧
    headerVals r.headers b!"transfer-encoding" = [] ∧
    (∀ v ∈ headerVals r.headers b!"content-length", parseNat? v = some r.contentLength) :=
  ⟨Spec.parseRequest_method_token head r h, Spec.parseRequest_minor head r h,
    Spec.parseRequest_fields head r h, Spec.parseRequest_no_transfer_encoding head r h,
    Spec.parseRequest_content_length head r h⟩

/-- **R2. What a client sends cannot start a new line anywhere.** Header values carry no NUL,
CR or LF; the host carries none of NUL, CR, LF, space, `/`, `"`, `<`; the query is made of
request-target bytes. So a value copied into a response header, a log line, a redirect or an
upstream request cannot inject a header or a request (CWE-113, CWE-93).
Source: RFC 9110 §5.5, RFC 9112 §3.2. -/
theorem R2_request_values_inert (head : Bytes) (r : Request) (h : parseRequest head = .ok r) :
    (∀ f ∈ r.headers, ∀ c ∈ f.2, c ≠ 0 ∧ c ≠ 10 ∧ c ≠ 13) ∧
    (∀ host, r.host = some host →
      ∀ c ∈ host, c ≠ 0 ∧ c ≠ 10 ∧ c ≠ 13 ∧ c ≠ 32 ∧ c ≠ 47 ∧ c ≠ 34 ∧ c ≠ 60) ∧
    (∀ q, r.query = some q → ∀ c ∈ q, targetByteOk c = true) :=
  ⟨Spec.parseRequest_values_no_crlf head r h, Spec.parseRequest_host_safe head r h,
    fun q hq => Spec.parseRequest_query_ok head r q h hq⟩

/-! ## Paths (RFC 3986) -/

/-- **R3. A request path is decoded exactly once, then normalised into safe segments.** The path
is percent-decoded once and never again (RFC 3986 §2.4; decoding twice turned `/%2561dmin` into
`/admin` behind the back of the location that was checked). The result has no empty, `.`, `..`,
slash or NUL segment. Its `$uri` reads back as the same path, and starts with exactly one `/`
(so `$uri` in a `Location` header can never become `//other-host`).
Source: RFC 3986 §2.4, §5.2.4; nginx `$uri`. primary-spec -/
theorem R3_path_normalisation (raw : Bytes) (np : NPath) (h : normalizePath raw = some np) :
    (∃ d, percentDecode raw = some d ∧ normalizeDecoded d = some np) ∧
    (∀ s ∈ np.segs, Safe s) ∧
    normalizeDecoded np.uri = some np ∧
    (np.uri.head? = some 47 ∧ np.uri.tail.head? ≠ some 47) :=
  ⟨Spec.normalizePath_decodes_once raw np h, Spec.normalizePath_segments_safe raw np h,
    Spec.normalizePath_uri_stable raw np h, Spec.normalizePath_uri_rooted raw np h⟩

/-! ## Choosing the location (nginx `location`) -/

/-- **R4. The location is chosen in nginx's order.** The chosen location is a configured one and
matches the URI. If it is a prefix location, no matching prefix is longer. If it is a regex
location, it is the first regex location (in configuration order) that matches. If a plain prefix
location was chosen, no regex location matches. Which location is chosen decides which
`auth_basic` and which directory apply, so this order is a security property.
Source: nginx documentation, `location`. primary-spec -/
theorem R4_location_order (locs : List Location) (uri : Bytes) (l : Location)
    (h : selectLocation locs uri = some l) :
    l ∈ locs ∧ matchesLoc l uri = true ∧
    (isPrefixLoc l = true → ∀ l' ∈ locs, isPrefixLoc l' = true → isPrefixB l'.uri uri = true →
      l'.uri.length ≤ l.uri.length) ∧
    (∀ re, l.kind = .regex re → locs.find? (regexHit uri) = some l) ∧
    (l.kind = .pre → locs.find? (regexHit uri) = none) :=
  ⟨(Spec.selectLocation_sound locs uri l h).1, (Spec.selectLocation_sound locs uri l h).2,
    Spec.selectLocation_longest locs uri l h, fun re hk => Spec.selectLocation_regex locs uri l re h hk,
    Spec.selectLocation_prefix_no_regex locs uri l h⟩

/-- **R5. An exact location always wins.** If a `location = /uri` equals the URI, an exact
location for that URI is chosen, whatever else is configured.
Source: nginx documentation, `location`. -/
theorem R5_exact_location_wins (locs : List Location) (uri : Bytes)
    (he : ∃ l ∈ locs, l.kind = .exact ∧ l.uri = uri) :
    ∃ l, selectLocation locs uri = some l ∧ l.kind = .exact ∧ l.uri = uri :=
  Spec.selectLocation_exact locs uri he

/-- **R6. The regex matcher is exact.** For every compiled regex and every URI, the matcher
answers yes exactly when the URI is in the regex's language, given by the textbook inductive
semantics `Matches`. (How nginx regex syntax compiles to `Re` is checked by vectors; see
"Outside this contract", item 5.)
Source: Brzozowski derivatives; nginx `location ~`. primary-spec -/
theorem R6_regex_exact (re : Re) (uri : Bytes) : regexMatches re uri = true ↔ Matches re uri :=
  Spec.regexMatches_iff re uri

/-! ## Serving files (nginx `root`, `alias`, `index`, `autoindex`, `try_files`) -/

/-- **R7. No path traversal.** For every configuration, request and file-system state, every path
the server serves or lists is the chosen location's directory (`alias`, else `root`) followed by
safe segments. This includes nginx's own `alias` off-by-slash traversal
(`location /img { alias /data/img/; }` with `GET /img../secret`).
Source: CWE-22; nginx `root`, `alias`. primary-spec -/
theorem R7_no_traversal (h : HttpConf) (sv : Server) (req : Request) (v : Vars) (raw : Bytes)
    (np : NPath) (hn : normalizePath raw = some np) (o : Bytes → Option Kind) :
    let l := (selectLocation sv.locations np.uri).getD defaultLocation
    ((route h sv req v np).run o).Touches (Under (baseOf l (effective h sv l))) :=
  Spec.route_serves_under h sv req v raw np hn o

/-- **R8. Files outside the served directory cannot change the answer.** Two file systems that
agree on everything under the location's directory give the same answer, whatever else exists,
changes or is missing on the machine (no existence oracle for files outside the tree).
Source: CWE-200, CWE-22. -/
theorem R8_outside_irrelevant (h : HttpConf) (sv : Server) (req : Request) (v : Vars)
    (raw : Bytes) (np : NPath) (hn : normalizePath raw = some np) (o₁ o₂ : Bytes → Option Kind) :
    let l := (selectLocation sv.locations np.uri).getD defaultLocation
    (∀ path, Under (baseOf l (effective h sv l)) path → o₁ path = o₂ path) →
    (route h sv req v np).run o₁ = (route h sv req v np).run o₂ :=
  Spec.route_outside_irrelevant h sv req v raw np hn o₁ o₂

/-- **R9. With `root`, the file named by the URI is served, and no other.** A GET or HEAD for a
file path in a plain `root` location looks at exactly `root ++ $uri`: it serves that file if it
exists, redirects to `$uri/` if it is a directory, and answers 404 otherwise.
Source: nginx documentation, `root`. -/
theorem R9_root_serves_named_file (h : HttpConf) (sv : Server) (req : Request) (v : Vars)
    (raw : Bytes) (np : NPath) (hn : normalizePath raw = some np) (o : Bytes → Option Kind)
    (l : Location) (hl : (selectLocation sv.locations np.uri).getD defaultLocation = l)
    (hsv : sv.ret = none) (hret : l.ret = none) (hpx : l.proxy = none)
    (htf : l.tryFiles = none) (hal : l.alias = none)
    (hm : req.method = b!"GET" ∨ req.method = b!"HEAD") (hd : np.dir = false) :
    let root := dropTrailingSlash ((effective h sv l).root.getD defaultRoot)
    (route h sv req v np).run o =
      match o (root ++ np.uri) with
      | some (.file size mtime) => .file (root ++ np.uri) size mtime
      | some .dir => .redirect 301 (withQuery (percentEncode (np.uri ++ [47])) req.query)
      | none => .error 404 :=
  Spec.route_serves_root_file h sv req v raw np hn o l hl hsv hret hpx htf hal hm hd

/-- **R10. With `alias`, the location prefix is replaced, and nothing else.** For
`location /p/ { alias /dir/; }` (with or without the trailing slashes), a GET or HEAD for
`/p/x/y` looks at exactly `/dir/x/y`.
Source: nginx documentation, `alias`. -/
theorem R10_alias_replaces_prefix (h : HttpConf) (sv : Server) (req : Request) (v : Vars)
    (raw : Bytes) (np : NPath) (hn : normalizePath raw = some np) (o : Bytes → Option Kind)
    (l : Location) (hl : (selectLocation sv.locations np.uri).getD defaultLocation = l)
    (hsv : sv.ret = none) (hret : l.ret = none) (hpx : l.proxy = none)
    (htf : l.tryFiles = none) (a : Bytes) (hal : l.alias = some a)
    (hm : req.method = b!"GET" ∨ req.method = b!"HEAD") (hd : np.dir = false)
    (p rest : List Bytes) (hsegs : np.segs = p ++ rest) (hne : rest ≠ [])
    (hpre : l.uri = joinSegs p ∨ l.uri = joinSegs p ++ [47]) :
    let file := dropTrailingSlash a ++ joinSegs rest
    (route h sv req v np).run o =
      match o file with
      | some (.file size mtime) => .file file size mtime
      | some .dir => .redirect 301 (withQuery (percentEncode (np.uri ++ [47])) req.query)
      | none => .error 404 :=
  Spec.route_serves_alias_file h sv req v raw np hn o l hl hsv hret hpx htf a hal hm hd p rest
    hsegs hne hpre

/-- **R11. No directory listing unless it is switched on.** If the answer is a directory
listing, `autoindex on` is in effect for the location that handled the request.
Source: nginx documentation, `autoindex`; CWE-548. -/
theorem R11_listing_only_if_enabled (h : HttpConf) (sv : Server) (req : Request) (v : Vars)
    (np : NPath) (o : Bytes → Option Kind) (p : Bytes)
    (hr : (route h sv req v np).run o = .autoindex p) :
    let l := (selectLocation sv.locations np.uri).getD defaultLocation
    (effective h sv l).autoindex = some true :=
  Spec.route_lists_only_if_enabled h sv req v np o p hr

/-- **R12. `try_files $uri $uri/ …` serves the file the request names.** In a `root` location
whose `try_files` entries before the fallback are `$uri` or `$uri/`, the only file that can be
served is `root ++ $uri` of the request itself: the URI the location (and its access check) was
chosen on. A file is never served for a directory path.
Source: nginx documentation, `try_files`. -/
theorem R12_try_files_uri (h : HttpConf) (sv : Server) (req : Request) (v : Vars)
    (raw : Bytes) (np : NPath) (hn : normalizePath raw = some np) (hv : v.uri = np.uri)
    (o : Bytes → Option Kind) (l : Location)
    (hl : (selectLocation sv.locations np.uri).getD defaultLocation = l)
    (hal : l.alias = none) (items : List Bytes) (last : Bytes)
    (htf : l.tryFiles = some (items ++ [last]))
    (hitems : ∀ i ∈ items, i = b!"$uri" ∨ i = b!"$uri/")
    (path : Bytes) (size : Nat) (mtime : Int)
    (hr : (route h sv req v np).run o = .file path size mtime) :
    path = dropTrailingSlash ((effective h sv l).root.getD defaultRoot) ++ np.uri :=
  Spec.tryFiles_uri_serves_request_file h sv req v raw np hn hv o l hl hal items last htf hitems
    path size mtime hr

/-- **R13. Internal redirects stay inside the same guarantees.** When routing ends in an internal
redirect (an index file, a `try_files` fallback), the new path is made of safe segments again,
and routing it (with any method, query and variables) is again confined to the directory of the
location chosen for it. A written redirect target (`try_files` fallback, `error_page`) is not
decoded, and its query is made of request-target bytes.
Source: nginx `index`, `try_files`, `error_page`; RFC 3986 §2.4. -/
theorem R13_internal_redirects (h : HttpConf) (sv : Server) (req req' : Request) (v v' : Vars)
    (raw : Bytes) (np : NPath) (hn : normalizePath raw = some np) (o : Bytes → Option Kind)
    (np' : NPath) (q : Option Bytes) (hr : (route h sv req v np).run o = .internal np' q) :
    (∀ s ∈ np'.segs, Safe s) ∧
    (let l := (selectLocation sv.locations np'.uri).getD defaultLocation
     (route h sv req' v' np').Confined (Under (baseOf l (effective h sv l)))) ∧
    (∀ u np₂ q₂, internalTarget u = some (np₂, some q₂) → ∀ c ∈ q₂, targetByteOk c = true) :=
  ⟨Spec.route_internal_safe h sv req v np (normalizePath_safe raw np hn) o np' q hr,
    Spec.route_confined_after_redirect h sv req req' v v' raw np hn o np' q hr,
    fun u np₂ q₂ ht => Spec.internalTarget_query_ok u np₂ q₂ ht⟩

/-! ## Access control (nginx `auth_basic`, RFC 7617) -/

/-- **R14. A file is served only as a file of the location whose access check passed.** If the
answer is a file, it is the file of some path that selects the *same* location that handled the
request, and that location's `auth_basic` check passed for the request's credentials. A
`try_files` entry that names another location's file is handed to that location (internal
redirect), so its own check decides.
Source: nginx `auth_basic`; CWE-284, CWE-863. primary-spec -/
theorem R14_file_authorized (h : HttpConf) (sv : Server) (req : Request) (v : Vars)
    (np : NPath) (users : Bytes → List (Bytes × Bytes)) (authz : Option Bytes)
    (o : Bytes → Option Kind) (p : Bytes) (size : Nat) (mtime : Int)
    (hr : (routeAuth h sv req v np users authz).run o = .file p size mtime) :
    let l := (selectLocation sv.locations np.uri).getD defaultLocation
    ∃ np', (selectLocation sv.locations np'.uri).getD defaultLocation = l ∧
      FileOf l (effective h sv l) np' p ∧
      authDenied (effective h sv l) users authz = false :=
  Spec.routeAuth_file_authorized h sv req v np users authz o p size mtime hr

/-- **R15. No content without access.** If the answer hands out content (a file, a directory
listing or a proxied response), the `auth_basic` check of the location that handled the request
passed. A `return` may answer without credentials, as in nginx, but never with content.
Source: nginx `auth_basic`; CWE-284. -/
theorem R15_content_authorized (h : HttpConf) (sv : Server) (req : Request) (v : Vars)
    (np : NPath) (users : Bytes → List (Bytes × Bytes)) (authz : Option Bytes)
    (o : Bytes → Option Kind)
    (hc : ((routeAuth h sv req v np users authz).run o).isContent = true) :
    authDenied (effective h sv ((selectLocation sv.locations np.uri).getD defaultLocation))
      users authz = false :=
  Spec.routeAuth_content_authorized h sv req v np users authz o hc

/-- **R16. Credentials are checked against the user file, with bounded work.** Access is granted
only for an `Authorization` value that decodes to a user name and password, where the user is in
the file and the password verifies against that user's hash. Passwords longer than
`maxPasswordLen` (511) are refused before any hashing, and the SHA-256-crypt work for an accepted
length is bounded (no allocation-based denial of service).
Source: RFC 7617; nginx `auth_basic_user_file`; CWE-400. primary-spec -/
theorem R16_basic_auth :
    (∀ (users : List (Bytes × Bytes)) (authz : Option Bytes), basicOk users authz = true →
      ∃ v u p hash, authz = some v ∧ basicCreds v = some (u, p) ∧ (u, hash) ∈ users ∧
        verifyCrypt hash p = true) ∧
    (∀ h pw : Bytes, maxPasswordLen < pw.length → verifyCrypt h pw = false) ∧
    (∀ pw : Bytes, pw.length ≤ maxPasswordLen → (repeatB (toBA pw) (toBA pw).size).size ≤ 511 * 511) :=
  ⟨fun users authz h => Spec.basicOk_sound users authz h,
    fun h pw hl => Spec.verifyCrypt_long_password h pw hl,
    fun pw hl => Spec.cryptWork_bounded pw hl⟩

/-! ## Reverse proxy (nginx `proxy_pass`) -/

/-- **R17. The upstream gets the path that was routed, and nothing it could misread.** With
`proxy_pass` without a URI part, the upstream's target is the routed path (decoded once,
normalised) re-encoded so that only unreserved bytes, `/` and `%XX` remain, followed by the query;
decoding it gives back exactly the routed path, and no segment is one that some servers read as
`..` (`..;`, a backslash). For both `proxy_pass` forms, the whole target is made of request-target
bytes whenever the query is (R2, R13), so it has no CR, LF, space or NUL: no request splitting
towards the upstream.
Source: nginx `proxy_pass`; CWE-436 (path confusion), CWE-93. primary-spec -/
theorem R17_proxy_target (h : HttpConf) (sv : Server) (req : Request) (v : Vars) (np : NPath)
    (o : Bytes → Option Kind) (up : Upstream) (target : Bytes)
    (hr : (route h sv req v np).run o = .proxy up target) :
    (up.uri = none → ∃ p, target = withQuery p req.query ∧ percentDecode p = some np.uri ∧
      (∀ c ∈ p, proxySafeByte c = true ∨ c = 37) ∧ (∀ s ∈ np.segs, proxyAmbiguous s = false)) ∧
    ((∀ q, req.query = some q → ∀ c ∈ q, targetByteOk c = true) →
      ∀ c ∈ target, targetByteOk c = true) :=
  ⟨fun hu => Spec.route_proxy_target h sv req v np o up target hr hu,
    fun hq => Spec.route_proxy_target_clean h sv req v np o up target hr hq⟩

/-! ## Responses (RFC 9110, RFC 9112) -/

/-- **R18. No response splitting.** A rendered response head has exactly one line per header
plus the status line and the empty line: header names are reduced to token bytes and values to
legal field bytes, so no value from a client, a file name or the configuration can add a header
or end the head early.
Source: RFC 9112 §4–§5; CWE-113. primary-spec -/
theorem R18_no_response_splitting (code : Nat) (hs : List (Bytes × Bytes)) :
    (renderHead code hs).count 10 = hs.length + 2 ∧
    (∀ n, ∀ c ∈ cleanName n, c ≠ 0 ∧ c ≠ 10 ∧ c ≠ 13 ∧ c ≠ 32 ∧ c ≠ 58) ∧
    (∀ v, ∀ c ∈ cleanValue v, c ≠ 0 ∧ c ≠ 10 ∧ c ≠ 13) :=
  ⟨Spec.renderHead_lines code hs, Spec.renderHead_names_safe, Spec.renderHead_values_safe⟩

/-- **R19. Every response says where it ends.** A response with an in-memory body (`return`,
error pages, listings) and a bodyless status (1xx, 204, 304) is its head alone, with no
`Content-Length` and no body; any other carries `Content-Length` equal to its body length, and
the body follows unless the request was HEAD. Every file answer (whole, partial, or 416) carries a
`Content-Length` equal to the bytes that go with it. `return` only produces 200–599 or 444.
Source: RFC 9110 §6.4.1, §8.6, §9.3.2, §15.5.17; RFC 9112 §6.3. primary-spec -/
theorem R19_response_framing :
    (∀ head code pre ct body post, bodyless code = true →
      simpleWire head code pre ct body post = renderHead code (pre ++ post)) ∧
    (∀ head code pre ct body post, bodyless code = false →
      simpleWire head code pre ct body post =
        renderHead code (pre ++ [(b!"Content-Type", ct), (b!"Content-Length", decDigits body.length)] ++ post) ++
          (if head then [] else body)) ∧
    (∀ mime size tag lm rr,
      (b!"Content-Length", decDigits (((rangeResponse mime size tag lm rr).body.map (·.2)).getD 0)) ∈
        (rangeResponse mime size tag lm rr).headers) ∧
    (∀ args c t, parseReturn args = .ok (c, t) → (200 ≤ c ∧ c ≤ 599) ∨ c = 444) :=
  ⟨fun head code pre ct body post hb => Spec.simpleWire_bodyless head code pre ct body post hb,
    fun head code pre ct body post hb => Spec.simpleWire_framed head code pre ct body post hb,
    fun mime size tag lm rr => Spec.rangeResponse_framed mime size tag lm rr,
    fun args c t h => Spec.parseReturn_code args c t h⟩

/-- **R20. A file response never reads outside the file.** Whatever `Range`, `If-Range` and
conditional headers the client sends, the byte range a file response sends lies within the file,
and its `Content-Length` is that range's length.
Source: RFC 9110 §14; CWE-125. primary-spec -/
theorem R20_ranges_in_file (req : Request) (mime : Bytes) (size : Nat) (mtime : Int)
    (off len : Nat) (h : (fileResponse req mime size mtime).body = some (off, len)) :
    off + len ≤ size ∧
      (b!"Content-Length", decDigits len) ∈ (fileResponse req mime size mtime).headers :=
  Spec.fileResponse_body_in_file req mime size mtime off len h

/-- **R21. 304 Not Modified exactly when the client's copy is current.** `If-None-Match` decides
when present (weak comparison, `*` matches); otherwise `If-Modified-Since` must equal the file's
`Last-Modified`.
Source: RFC 9110 §13.1.2, §13.1.3, §13.2.2. primary-spec -/
theorem R21_not_modified (req : Request) (tag lm : Bytes) :
    notModified req tag lm = true ↔
      (∃ inm, header? req.headers b!"if-none-match" = some inm ∧ etagMatches inm tag = true) ∨
      (header? req.headers b!"if-none-match" = none ∧
        header? req.headers b!"if-modified-since" = some lm) :=
  Spec.notModified_iff req tag lm

/-- **R22. gzip is lossless and only used when it may be.** Decompressing what the gzip encoder
produces gives back the original bytes, for every input and level. A gzip encoding is chosen only
when the client accepts gzip, did not ask for a range, `gzip on` is in effect and the file is at
most `gzipMaxSize` (bounded memory).
Source: RFC 1952; RFC 9110 §8.4, §12.5.3; nginx `gzip`. -/
theorem R22_gzip :
    (∀ (data : ByteArray) (level : UInt8) (maxOut : Nat), data.size ≤ maxOut →
      Zip.Native.GzipDecode.decompressSingle (Zip.Native.GzipEncode.compress data level) maxOut =
        .ok data) ∧
    (∀ eff req mime size, gzipApplies eff req mime size = true →
      acceptsGzip req.headers = true ∧ header? req.headers b!"range" = none ∧
        eff.gzip = some true ∧ size ≤ gzipMaxSize) :=
  ⟨fun data level maxOut h => Spec.gzip_roundtrip data level maxOut h,
    fun eff req mime size h => Spec.gzipApplies_requires eff req mime size h⟩

/-- **R23. Directory listings cannot inject markup or point elsewhere.** File names are
HTML-escaped (no `<`, `>`, `"`), and every link is a relative path inside the listed directory
(no `:` and no `/` before the directory slash), so a file called `javascript:alert(1)` or
`//evil` stays a file name.
Source: CWE-79; RFC 3986 §4.2. -/
theorem R23_listing_inert :
    (∀ b, ∀ c ∈ htmlEscape b, c ≠ 60 ∧ c ≠ 62 ∧ c ≠ 34) ∧
    (∀ e : Entry, ∃ seg, (∀ c ∈ seg, c ≠ 58 ∧ c ≠ 47) ∧
      (autoindexHref e = seg ∨ autoindexHref e = seg ++ [47])) :=
  ⟨Spec.htmlEscape_no_markup, Spec.autoindexHref_relative⟩

/-! ## Virtual hosts and variables (nginx `server_name`) -/

/-- **R24. The server block is chosen as nginx does, and only for hosts it names.** The chosen
server is configured and listens on the request's port. If some server on that port names the
host exactly, the chosen one does. A server chosen by wildcard has a `*.dom`/`.dom` name that
matches the host (with the dot boundary: `*.example.com` does not match `evil-example.com`).
Source: nginx documentation, `server_name`. primary-spec -/
theorem R24_server_choice (servers : List Server) (port : Nat) :
    (∀ host s, selectServer servers port host = some s →
      s ∈ servers ∧ s.listens.any (·.port == port) = true) ∧
    (∀ h s, s ∈ serversOn servers port → h ∈ s.names →
      ∃ s', selectServer servers port (some h) = some s' ∧ h ∈ s'.names) ∧
    (∀ h s, bestWildcard h (serversOn servers port) = some s →
      s ∈ serversOn servers port ∧
        ∃ p ∈ s.names, (p.head? = some 42 ∨ p.head? = some 46) ∧ nameMatches p h = true) ∧
    (∀ dom host, nameMatches (b!"*." ++ dom) host = true → ∃ p, host = p ++ (46 :: dom)) :=
  ⟨fun host s h => Spec.selectServer_port servers port host s h,
    fun h s hs hn => Spec.selectServer_exact servers port h s hs hn,
    fun h s hb => Spec.selectServer_wildcard servers port h s hb,
    fun dom host h => Spec.nameMatches_wildcard dom host h⟩

/-- **R25. `$server_name` comes from the configuration, never from the request.** It is the
`serverName` the server sets from the chosen `server` block (its first name). So
`return 301 https://$server_name$request_uri;` cannot be steered to a host the client names
(open redirect, cache poisoning).
Source: nginx `$server_name`; CWE-601. primary-spec -/
theorem R25_server_name_from_config (v : Vars) : v.lookup b!"server_name" = some v.serverName :=
  Spec.lookup_server_name v

/-! ## Protocol details the shell relies on (RFC 9110) -/

/-- **R26. Small RFC MUSTs.** `100 Continue` is only ever wanted for an HTTP/1.1 client
(RFC 9110 §10.1.1). A 405 from routing carries `Allow: GET, HEAD` (§15.5.6). Every `401`
challenge header is a token name with a legal value (§11.6.1).
Source: RFC 9110. -/
theorem R26_rfc_musts :
    (∀ r : Request, r.wants100Continue = true → r.minor = 1) ∧
    (∀ eff : Settings, (b!"Allow", b!"GET, HEAD") ∈ errorExtraHeaders eff 405) ∧
    (∀ eff : Settings, ∀ hv ∈ authChallenge eff, isToken hv.1 = true ∧ validValue hv.2 = true) :=
  ⟨Spec.wants100_only_http11, Spec.errorExtraHeaders_405, Spec.authChallenge_valid⟩

end LeanNginx.Requirements
