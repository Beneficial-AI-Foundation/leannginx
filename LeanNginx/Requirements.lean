import LeanNginx.SpecConfig
import LeanNginx.SpecCore
import LeanNginx.SpecServe
import LeanNginx.SpecAuthRegex
import LeanNginx.SpecCond
/-!
# leannginx: the requirements

This file is the contract. It is short on purpose: a person should be able to read it in an
afternoon and decide whether these are the right promises for a web server that faces the
internet. Everything else in the repository (about 15,000 lines of implementation and proofs) does
not need that reading, because Lean checks it against the statements below on every build.

How to read a requirement:

* **The sentence** says what the server shall do, in plain words, with its source: an RFC
  section, the nginx documentation, or a known attack class (CWE).
* **The Lean statement** says the same thing exactly. It is written out in full here, in terms of
  the pure functions the server runs (`parseRequest`, `normalizePath`, `selectLocation`, `route`,
  `routeAuth`, `serveRequest`, `frame`, `elabConfig`, `renderHead`, `simpleWire`, …), so it can be
  read without opening the specification.
* **The proof** cites theorems of the specification (`LeanNginx/Spec.lean`, `SpecConfig.lean`,
  `SpecCore.lean`, `SpecServe.lean`, `SpecAuthRegex.lean`, `SpecCond.lean`, all in namespace
  `LeanNginx.Spec`, with
  their conformance vectors). If a definition changes so that a requirement no longer holds, the
  build fails here.

Requirements quantify over *every* configuration, request, credential and file-system state
(`o : Bytes → Option Kind` answers each `stat` question; the theorems hold for every answer).

Vocabulary used below (all defined in the code):

*Requests and paths.*
`targetByteOk c` – a byte a request target may carry: no control byte, space or DEL.
`headerVals hs n` – the values of the fields named `n` (lower case), in order.
`singletonFields` – `host`, `authorization`, `if-modified-since`, `if-unmodified-since`,
`if-match`, `if-none-match`, `if-range`, `expect`: fields nginx refuses to see twice.
`headLines`, `splitOnByte`, `parseVersion`, `parseTarget`, `parseField` – the head's lines, a split
at every given byte, `HTTP/1.x`, origin or absolute form, and one `name: value` line.
`r.originTarget` – nginx's `$request_uri`: the target as sent, without scheme and authority.
`Safe s` – a path segment that is non-empty, not `.`/`..`, without `/` and NUL.
`Under base p` – `p` is `base` followed by `/seg₁/…/segₙ` with every segment `Safe`.
`baseOf l eff` – the directory a location serves from: its `alias`, else its effective `root`.
`FileOf l eff np p` – `p` is the file that path `np` names inside location `l`.
`prog.Confined P` – every path the routing/serving program `prog` `stat`s, serves or lists
satisfies `P`, whatever the file system answers.

*Regexes.* `Matches re s` – the textbook inductive semantics of `Re`. `splitTopAlts p` – `p`'s
top-level `|` alternatives. `startAnchored`/`endAnchored`/`altBody` – an alternative's leading
`^`, trailing unescaped `$`, and what is between them; `parseAlt ci fuel body` parses that body
(`fuel` is the recursion bound `compileAlt` uses). `isRegexMeta c` – one of `\ ^ $ . | ? * + ( ) [
] { }`. `posixSpec name` – the ASCII definition of the POSIX class `[:name:]`.

*Responses.* `bodyless code` – 1xx, 204 or 304: statuses whose responses never carry content.
`httpDate t` – the IMF-fixdate of `t` seconds since the epoch; `parseHttpDate b` – the instant of
an HTTP-date in any of its three formats (IMF-fixdate, RFC 850, asctime). `lastModified mtime now`
– `min mtime now`, the `Last-Modified` time of a file. `etag size mtime` – nginx's entity tag;
`weakEtag t` – its `W/` form; `fileTag gz size mtime` – the tag of a file's 200 (weak when
compressed, `gz`); `fileVary gz vary` – its `Vary` field (only when compressed, with
`gzip_vary`). `tagList v` – the comma-separated members of an entity-tag list field;
`etagMatches v t`, `ifMatchHolds v t`, `ifRangeHolds ir t lm` – `If-None-Match` (weak
comparison, `*`), `If-Match` (strong comparison, `*`), `If-Range` (strong comparison or exact
date). `preconditions m hs tag lm` – what `If-Match`, `If-Unmodified-Since`, `If-None-Match`,
`If-Modified-Since` decide (`proceed`, `notModified`, `failed`). `rangeFor req size` – the range
of a GET (`resolveRange`), `full` for every other method. `fileAnswer req size tag lm` – the
answer for a file (`whole`, `part a b`, `unsat`, `notModified`, `failed`); `rfcFileAnswer` – the
same question answered by RFC 9110 §13.2.2's steps, written out one by one in `SpecCond.lean`.
`condFinal h req f` – the preconditions of a `return` text or listing answered 200.
`aeItems hs`/`aeRefused ps` – the `Accept-Encoding` codings with their parameters, and whether
the parameters say `q=0`. `wildScore h s` – the length of `s`'s longest wildcard name matching `h`.

*Configuration.* `httpDirs`, `serverDirs b`, `locDirs b` – the `http`, `server`, `location`
directives of a block, in text order. `authOf b` – the `auth_basic` value written in block `b`
(`none` if it has none). `Forall2 R xs ys` – equal lengths, `R` relates the elements position by
position. `Accepted ctx d` – directive `d` may stand in a block of kind `ctx`: it is not refused
for security and is either implemented and allowed there, or a listed no-effect knob without a
block. `securityNames`, `securityRejected` – access-control and header-rewriting directives of
stock nginx that are not implemented (`allow`, `deny`, `satisfy`, `limit_except`, `if`,
`rewrite`, `proxy_set_header`, `ssl_verify_client`, …). `framingHeaders` –
`content-length`, `transfer-encoding`, `connection`. `locKey l` – the key under which nginx calls
two locations duplicates (`=` URIs, prefix/`^~` URIs; regexes have none). `escQ w` – `w` with a
backslash before every `"` and `\`.

*Serving and the proxy.* `serveRequest h port req vars users` – the whole answer to a request,
following internal redirects and `error_page` for at most `maxHops` hops; its `.run o` is the
`Final` answer the shell sends. `Final.source` – the routing action (file, listing, proxy) a final
answer hands out. `answerRequest h port tls sni req vars users` – what the shell runs: 421 when
`misdirected`, else `serveRequest` with `condFinal` on its answer (`tls`: the connection is TLS,
`sni`: the name its handshake asked for). `certServer servers port sni` – the server whose
certificate the handshake sent (the SNI name's, or the port's default without SNI). `tooLargeCode buf` – 414 or 431 for a head over `maxHead`;
`skipNL buf 0` – where the request line starts. `closesStream` – statuses after which the connection is closed. `NoEndBefore
buf k` – no request head ends in `buf` before position `k`. `wireName n` – a field name as
rendered, lower-cased. `hopByHop`, `hiddenUpstream` – fields never forwarded to the upstream,
never relayed from it. `connTokens hs` – the field names listed in `Connection`. `UpFrame` – how
an upstream body ends (`none`, `length n`, `chunked`, `close`). `GoodChunk ch` – a chunk with a
non-empty hex size of at most 16 digits equal to its (non-empty) data's length.

## Outside this contract

What these requirements do **not** cover, so that nobody reads more into them than is there:

1. **The IO shell (`Main.lean`).** It is not verified; it moves bytes and asks the pure layer
   for every decision. The loop over internal redirects and `error_page` (R29), request framing
   and keep-alive (R30), the proxy's heads and body framing (R31), error answers and log lines
   (R32) and redirects (R33) are pure functions with specs. Left to the shell: socket
   I/O, timeouts (read deadlines, `send_timeout` per write call, proxy connect and read timeouts
   of 60 s), reading files (including reaching the start of a planned range by reading and
   discarding, since Lean 4.35 has no seek; the range's bounds are R20), the small-file cache,
   reading a directory for a listing (`listDir`), the TLS handshake (LeanTLS), worker processes,
   and filling in the request's variables (`$request_uri` from `originTarget`, R25; `$host`,
   `$remote_addr`, `$server_name` from the chosen server).
2. **The file system is modelled as a function of path bytes.** Symlinks inside a served
   directory are followed; a file can change between the `stat` and the read. On a
   case-insensitive file system the shell enforces exact names below configured `root`/`alias`
   directories only, not below the implicit default root `html`.
3. **Header values from outside the pure layer:** only the `Date` value (the shell's clock) and
   the values of relayed upstream fields. A proxied response carries the upstream's fields except
   hop-by-hop, framing and hidden ones (R31); their values are only cleaned by `renderHead` (R18),
   not checked against their meaning.
4. **Not implemented, and not claimed:** preconditions on answers other than files, `return`
   texts and listings answered 200 (proxied answers are forwarded unevaluated, as RFC 9110 §13.2.1
   asks of a server that is not the origin); trailing
   wildcard and regex server names (refused by `nginx -t`); listen-address based server
   selection (port only); regex captures. `client_max_body_size` is enforced only in `http`;
   inside `server`/`location` it is refused by `nginx -t` rather than ignored. An `error_page`
   hop is a GET (HEAD stays HEAD), so a proxied error page is fetched with GET and without the
   request body.
5. **Regex.** R6 proves the matcher exact for the compiled regex (`Re`) and proves the
   translation from nginx/PCRE syntax for anchors (with PCRE's `$` before a final newline),
   top-level alternation, literals, case folding, repetition (`*`, `{n}`, `{n,m}`, `{n,}`) and
   classes (`\d \w \s`, POSIX `[:name:]`); groups, other quantifiers and refused escapes are
   pinned by vectors (`vector_regex*`), not by a theorem against a PCRE semantics, and
   unsupported syntax is refused rather than guessed. Every compiled regex has at most 10,000
   nodes and one matching step at most squares that (`regex_deriv_size`); there is no proved
   bound on the work for a whole URI (finitely many derivatives is argued in `Regex.lean`).
6. **Configuration.** R28 proves the closed world: every directive `nginx -t` accepts is
   implemented and allowed where it stands, or a listed no-effect knob, and the access-control
   directives it does not implement are refused. What is not proved is that each accepted
   directive *behaves* as in nginx beyond what the requirements here state (R27 states it for
   `auth_basic`, the location list and quoted strings). `include` is expanded by the shell (file
   IO, globs, at most 10 levels deep) before elaboration; the theorems are about the expanded
   directive tree, so an `include` the shell left in place would be refused.
7. **Trusted base:** the Lean kernel and compiler, the C shim `c/reuseport.c`, libuv, and the
   LeanTLS and lean-zip libraries (their own specs apply; SHA-256 is pinned by the kernel-checked
   FIPS 180-4 vectors `sha_fips_*`, and SHA-256-crypt by Drepper's `rounds=1000` vector, R16).
   The axiom audit (`LeanNginx/Audit.lean`) shows that every theorem rests only on `propext`,
   `Classical.choice` and `Quot.sound` (plus lean-zip's `bv_decide` axioms for R22's round trip).
-/

namespace LeanNginx.Requirements
open LeanNginx LeanNginx.Proofs
-- `securityNames` is defined next to its theorems in `SpecConfig.lean` (see the vocabulary).
open LeanNginx.Spec (securityNames)
-- `rfcFileAnswer` (RFC 9110 §13.2.2 step by step) is defined in `SpecCond.lean` (see the vocabulary).
open LeanNginx.Spec (rfcFileAnswer rfcStep3 rfcStep4 rfcStep5)

/-! ## Requests (RFC 9112) -/

/-- **R1. A request is accepted only if it is well-formed and its body boundary is unambiguous.**
The method is a token, the version is HTTP/1.0 or 1.1, every field name is a token (stored in
lower case) and every value is made of legal field bytes. The request is exactly what its head
says: the request line split at single spaces, then one field per line, in order, nothing
dropped, merged or invented. A request with `Transfer-Encoding` is refused (411); every
`Content-Length` it carries states the length the server uses, and without one the body is empty,
so a front proxy and this server cannot disagree about where the request ends (request
smuggling, CWE-444). `Host`, `Authorization`, the conditional fields and `Expect` occur at most
once (nginx: "client sent duplicate header line"), and an HTTP/1.1 request has exactly one
`Host`.
Source: RFC 9112 §2–§6.3, §3.2; nginx `ngx_http_process_unique_header_line`. primary-spec -/
theorem R1_request_head (head : Bytes) (r : Request) (h : parseRequest head = .ok r) :
    isToken r.method = true ∧ r.minor ≤ 1 ∧
    (∀ f ∈ r.headers, isToken f.1 = true ∧ validValue f.2 = true ∧ lowerB f.1 = f.1) ∧
    (∃ line rest v thost, headLines head = line :: rest ∧
      splitOnByte 32 line = [r.method, r.target, v] ∧ parseVersion v = .ok r.minor ∧
      parseTarget r.target = .ok (thost, r.path, r.query) ∧ rest.mapM parseField = some r.headers) ∧
    headerVals r.headers b!"transfer-encoding" = [] ∧
    (∀ v ∈ headerVals r.headers b!"content-length", parseNat? v = some r.contentLength) ∧
    (headerVals r.headers b!"content-length" = [] → r.contentLength = 0) ∧
    (∀ n ∈ singletonFields, (headerVals r.headers n).length ≤ 1) ∧
    (r.minor = 1 → ∃ hv, headerVals r.headers b!"host" = [hv]) :=
  ⟨Spec.parseRequest_method_token head r h, Spec.parseRequest_minor head r h,
    fun f hf => ⟨(Spec.parseRequest_fields head r h f hf).1, (Spec.parseRequest_fields head r h f hf).2,
      Spec.parseRequest_names_lower head r h f hf⟩,
    Spec.parseRequest_head_lines head r h,
    Spec.parseRequest_no_transfer_encoding head r h, Spec.parseRequest_content_length head r h,
    Spec.parseRequest_no_content_length head r h, Spec.parseRequest_singletons head r h,
    Spec.parseRequest_http11_host head r h⟩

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
(so `$uri` in a `Location` header can never become `//other-host`). Normalisation is faithful:
a path of safe segments, percent-encoded as the server writes it, normalises back to exactly
those segments (so `normalizePath` cannot, say, map everything to `/`).
Source: RFC 3986 §2.4, §5.2.4; nginx `$uri`. primary-spec -/
theorem R3_path_normalisation :
    (∀ (raw : Bytes) (np : NPath), normalizePath raw = some np →
      (∃ d, percentDecode raw = some d ∧ normalizeDecoded d = some np) ∧
      (∀ s ∈ np.segs, Safe s) ∧
      normalizeDecoded np.uri = some np ∧
      (np.uri.head? = some 47 ∧ np.uri.tail.head? ≠ some 47)) ∧
    (∀ segs : List Bytes, (∀ s ∈ segs, Safe s) → segs ≠ [] →
      normalizePath (percentEncode (joinSegs segs)) = some { segs := segs, dir := false }) :=
  ⟨fun raw np h => ⟨Spec.normalizePath_decodes_once raw np h, Spec.normalizePath_segments_safe raw np h,
    Spec.normalizePath_uri_stable raw np h, Spec.normalizePath_uri_rooted raw np h⟩,
   fun segs hs hne => Spec.normalizePath_encode_join segs hs hne⟩

/-! ## Choosing the location (nginx `location`) -/

/-- **R4. The location is chosen in nginx's order.** The chosen location is a configured one and
matches the URI. If it is a prefix location, no matching prefix is longer. If it is a regex
location, it is the first regex location (in configuration order) that matches. If a plain prefix
location was chosen, no regex location matches. Conversely, when no exact location equals the URI
and the longest matching prefix is a `^~` location, that one is chosen, whatever regexes match.
Which location is chosen decides which `auth_basic` and which directory apply, so this order is a
security property.
Source: nginx documentation, `location`. primary-spec -/
theorem R4_location_order (locs : List Location) (uri : Bytes) :
    (∀ l, selectLocation locs uri = some l →
      l ∈ locs ∧ matchesLoc l uri = true ∧
      (isPrefixLoc l = true → ∀ l' ∈ locs, isPrefixLoc l' = true → isPrefixB l'.uri uri = true →
        l'.uri.length ≤ l.uri.length) ∧
      (∀ re, l.kind = .regex re → locs.find? (regexHit uri) = some l) ∧
      (l.kind = .pre → locs.find? (regexHit uri) = none)) ∧
    (∀ p ∈ locs, p.kind = .noRegex → isPrefixB p.uri uri = true →
      (∀ l ∈ locs, ¬ (l.kind = .exact ∧ l.uri = uri)) →
      (∀ l ∈ locs, isPrefixLoc l = true → isPrefixB l.uri uri = true →
        l = p ∨ l.uri.length < p.uri.length) →
      selectLocation locs uri = some p) :=
  ⟨fun l h => ⟨(Spec.selectLocation_sound locs uri l h).1, (Spec.selectLocation_sound locs uri l h).2,
    Spec.selectLocation_longest locs uri l h, fun re hk => Spec.selectLocation_regex locs uri l re h hk,
    Spec.selectLocation_prefix_no_regex locs uri l h⟩,
   fun p hp hk hm hex hmax => Spec.selectLocation_noRegex_wins locs uri p hex hp hk hm hmax⟩

/-- **R5. An exact location always wins.** If a `location = /uri` equals the URI, an exact
location for that URI is chosen, whatever else is configured.
Source: nginx documentation, `location`. -/
theorem R5_exact_location_wins (locs : List Location) (uri : Bytes)
    (he : ∃ l ∈ locs, l.kind = .exact ∧ l.uri = uri) :
    ∃ l, selectLocation locs uri = some l ∧ l.kind = .exact ∧ l.uri = uri :=
  Spec.selectLocation_exact locs uri he

/-- **R6. Location regexes mean what they say.** The matcher is exact: for every compiled regex
and every URI it answers yes exactly when the URI is in the regex's language (the textbook
inductive semantics `Matches`). The translation from nginx's PCRE syntax is exact on what decides
most access rules:
* a pattern matches exactly what one of its top-level `|` alternatives matches;
* an alternative matches `pre ++ mid ++ post` where its body matches `mid`; `^` forces `pre` to be
  empty, `$` forces `post` to be empty *or a single newline* (PCRE's `$`, which nginx uses: so
  `GET /admin%0A` is guarded by `location ~ ^/admin$`, as in nginx);
* a pattern without metacharacters matches exactly the URIs containing it;
* `~*` ignores ASCII case for every pattern;
* `\d`, `\w`, `\s` and POSIX classes `[:name:]` are their ASCII sets, and unknown POSIX names are
  refused;
* every compiled regex has at most `maxReSize` (10,000) nodes (no regex blows up the matcher).
Source: Brzozowski derivatives; PCRE2 `pcre2pattern`; nginx `location ~`, `~*`. primary-spec -/
theorem R6_regex_exact :
    (∀ (re : Re) (uri : Bytes), regexMatches re uri = true ↔ Matches re uri) ∧
    (∀ ci p r, compileRegex ci p = .ok r → ∀ s,
      Matches r s ↔ ∃ q ∈ splitTopAlts p, ∃ r', compileAlt ci q = .ok r' ∧ Matches r' s) ∧
    (∀ ci pat r, compileAlt ci pat = .ok r →
      ∃ core, parseAlt ci (4 * (altBody pat).length + 4) (altBody pat) = .ok (core, []) ∧
        ∀ s, Matches r s ↔ ∃ pre mid post, s = pre ++ mid ++ post ∧ Matches core mid ∧
          (startAnchored pat = true → pre = []) ∧
          (endAnchored pat = true → post = [] ∨ post = [10])) ∧
    (∀ p, (∀ c ∈ p, isRegexMeta c = false) → ∀ r, compileRegex false p = .ok r →
      ∀ s, Matches r s ↔ ∃ a b, s = a ++ p ++ b) ∧
    (∀ p r, compileRegex true p = .ok r → ∀ s, Matches r s ↔ Matches r (lowerB s)) ∧
    (∀ x : UInt8, CClass.mem ⟨false, digitR⟩ x = isDigit x ∧
      CClass.mem ⟨false, wordR⟩ x = (isDigit x || isAlpha x || x == 95) ∧
      CClass.mem ⟨false, spaceR⟩ x = (x == 32 || (9 ≤ x && x ≤ 13))) ∧
    (∀ name, (name ∈ posixNames →
        ∃ rs, posixClass name = some rs ∧ ∀ x, CClass.mem ⟨false, rs⟩ x = posixSpec name x) ∧
      (name ∉ posixNames → posixClass name = none)) ∧
    (∀ ci p r, compileRegex ci p = .ok r → r.size ≤ maxReSize) :=
  ⟨Spec.regexMatches_iff, fun ci p r h s => Spec.regex_alternation ci p r h s,
    fun ci pat r h => Spec.regex_anchors ci pat r h,
    fun p hp r h s => Spec.regex_literal p hp r h s,
    fun p r h s => Spec.regex_ci_lower p r h s, Spec.regex_escape_classes,
    Spec.regex_posix_classes, fun ci p r h => Spec.regex_size_cap ci p r h⟩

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

/-- **R16. Credentials are checked against the user file, exactly as nginx does, with bounded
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
theorem R16_basic_auth :
    (∀ (users : List (Bytes × Bytes)) (authz : Option Bytes), basicOk users authz = true ↔
      ∃ v u p hash pre post, authz = some v ∧ basicCreds v = some (u, p) ∧
        users = pre ++ (u, hash) :: post ∧ (∀ e ∈ pre, e.1 ≠ u) ∧ verifyCrypt hash p = true) ∧
    (∀ (hash : Bytes) (r : Nat) (s e : Bytes), parseCrypt5 hash = some (r, s, e) →
      1000 ≤ r ∧ r ≤ 999999999 ∧ s.length ≤ 16) ∧
    (∀ hash pw : Bytes, parseCrypt5 hash = none → verifyCrypt hash pw = false) ∧
    verifyCrypt b!"$5$rounds=1000$roundstoolow$yfvwcWrQ8l/K0DAWyuPMDNHpIVlTQebY9l/gL972bIC"
      b!"the minimum number is still observed" = true ∧
    (∀ h pw : Bytes, maxPasswordLen < pw.length → verifyCrypt h pw = false) ∧
    (∀ pw : Bytes, pw.length ≤ maxPasswordLen → (repeatB (toBA pw) (toBA pw).size).size ≤ 511 * 511) :=
  ⟨Spec.basicOk_exact, Spec.parseCrypt5_glibc_bounds, Spec.verifyCrypt_refuses_unparsed,
    Spec.verifyCrypt_drepper_rounds1000,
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

/-- **R19. Every response says where it ends, and an error status is an error.** A response with
an in-memory body (`return`, error pages, listings) and a bodyless status (1xx, 204, 304) is its
head alone, with no `Content-Length` and no body; a 205 has `Content-Length: 0` and no body (R38);
any other carries `Content-Length` equal to its body length, and the body follows unless the request was HEAD. Every file answer (whole, partial,
or 416) carries a `Content-Length` equal to the bytes that go with it. The decimal numbers the
server writes read back as the numbers it means. `return` only produces 200–599 or 444, and every
error routing produces is a 4xx or 5xx (400, 403, 404, 405, 500, or a `try_files … =code` clamped
to 400–599), unless it is a text-less `return code;`, which answers with the configured code.
Source: RFC 9110 §6.4.1, §8.6, §9.3.2, §15.5.17; RFC 9112 §6.3; nginx `return`, `try_files`.
primary-spec -/
theorem R19_response_framing :
    (∀ head code pre ct body post, bodyless code = true →
      simpleWire head code pre ct body post = renderHead code (pre ++ post)) ∧
    (∀ head code pre ct body post, bodyless code = false → code ≠ 205 →
      simpleWire head code pre ct body post =
        renderHead code (pre ++ [(b!"Content-Type", ct), (b!"Content-Length", decDigits body.length)] ++ post) ++
          (if head then [] else body)) ∧
    (∀ mime size tag lm rr,
      (b!"Content-Length", decDigits (((rangeResponse mime size tag lm rr).body.map (·.2)).getD 0)) ∈
        (rangeResponse mime size tag lm rr).headers) ∧
    (∀ n, n < 10 ^ 18 → parseNat? (decDigits n) = some n) ∧
    (∀ args c t, parseReturn args = .ok (c, t) → (200 ≤ c ∧ c ≤ 599) ∨ c = 444) ∧
    (∀ (h : HttpConf) (sv : Server) (req : Request) (v : Vars) (np : NPath)
      (o : Bytes → Option Kind) (c : Nat), (route h sv req v np).run o = .error c →
      let l := (selectLocation sv.locations np.uri).getD defaultLocation
      (400 ≤ c ∧ c ≤ 599) ∨ sv.ret = some (c, none) ∨ (sv.ret = none ∧ l.ret = some (c, none))) :=
  ⟨fun head code pre ct body post hb => Spec.simpleWire_bodyless head code pre ct body post hb,
    fun head code pre ct body post hb h205 => Spec.simpleWire_framed head code pre ct body post hb h205,
    fun mime size tag lm rr => Spec.rangeResponse_framed mime size tag lm rr,
    Spec.parseNat_decDigits_roundtrip,
    fun args c t h => Spec.parseReturn_code args c t h,
    fun h sv req v np o c hr => Spec.route_error_code h sv req v np o c hr⟩

/-- **R20. A file response never reads outside the file, and a 206 says what it carries.**
Whatever `Range`, `If-Range` and conditional headers the client sends, the byte range a file
response sends lies within the file, and its `Content-Length` is that range's length. A 206 sends
bytes `a` to `b` of the file (`a ≤ b < size`) and says so in `Content-Range: bytes a-b/size`.
Source: RFC 9110 §14.4, §15.3.7; CWE-125. primary-spec -/
theorem R20_ranges_in_file (req : Request) (mime : Bytes) (size : Nat) (mtime now : Int) (tag : Bytes) :
    (∀ off len, (fileResponse req mime size mtime now tag).body = some (off, len) →
      off + len ≤ size ∧
        (b!"Content-Length", decDigits len) ∈ (fileResponse req mime size mtime now tag).headers) ∧
    ((fileResponse req mime size mtime now tag).status = 206 →
      ∃ a b, a ≤ b ∧ b < size ∧ (fileResponse req mime size mtime now tag).body = some (a, b + 1 - a) ∧
        (b!"Content-Range",
            b!"bytes " ++ decDigits a ++ [45] ++ decDigits b ++ [47] ++ decDigits size) ∈
          (fileResponse req mime size mtime now tag).headers) :=
  ⟨fun off len h => Spec.fileResponse_body_in_file req mime size mtime now tag off len h,
    fun hs => Spec.fileResponse_partial req mime size mtime now tag hs⟩

/-- **R21. 304 Not Modified only when the client's copy is current.** A file is answered 304 only
for GET or HEAD, and only when `If-None-Match` lists its entity tag (weak comparison: `W/` is
ignored on both sides) or `*`, or, without `If-None-Match`, when the file was not modified after
the `If-Modified-Since` date (any of the three HTTP-date formats; an invalid date is ignored).
Equal ETags mean equal size and modification time, so a changed file never matches an old tag.
R37 gives the whole order of evaluation, including when a 304 is sent.
Source: RFC 9110 §8.8.3, §13.1.2, §13.1.3, §13.2.2. -/
theorem R21_not_modified :
    (∀ (req : Request) (size : Nat) (tag : Bytes) (lm : Int),
      fileAnswer req size tag lm = .notModified →
      (req.method = b!"GET" ∨ req.method = b!"HEAD") ∧
      ((∃ inm, header? req.headers b!"if-none-match" = some inm ∧ etagMatches inm tag = true) ∨
       (header? req.headers b!"if-none-match" = none ∧
         ∃ d, (header? req.headers b!"if-modified-since").bind parseHttpDate = some d ∧ lm ≤ d))) ∧
    (∀ inm tag, etagMatches inm tag = true ↔
      ∃ t ∈ tagList inm, opaqueTag t = opaqueTag tag ∨ t = b!"*") ∧
    (∀ (s s' : Nat) (m m' : Int), etag s m = etag s' m' → s = s' ∧ m.toNat = m'.toNat) :=
  ⟨Spec.fileAnswer_304, Spec.etagMatches_iff, Spec.etag_injective⟩

/-- **R22. gzip is lossless and only used when it may be.** Decompressing what the gzip encoder
produces gives back the original bytes, for every input and level. A gzip encoding is chosen only
when the client accepts gzip, did not ask for a range, `gzip on` is in effect and the file is at
most `gzipMaxSize` (bounded memory). A client that lists `gzip;q=0` never gets gzip, whatever
else it lists (`*` stands only for codings not named).
Source: RFC 1952; RFC 9110 §8.4, §12.5.3; nginx `gzip`. -/
theorem R22_gzip :
    (∀ (data : ByteArray) (level : UInt8) (maxOut : Nat), data.size ≤ maxOut →
      Zip.Native.GzipDecode.decompressSingle (Zip.Native.GzipEncode.compress data level) maxOut =
        .ok data) ∧
    (∀ eff req mime size, gzipApplies eff req mime size = true →
      acceptsGzip req.headers = true ∧ header? req.headers b!"range" = none ∧
        eff.gzip = some true ∧ size ≤ gzipMaxSize) ∧
    (∀ hs, ∀ i ∈ aeItems hs, i.1 = b!"gzip" → aeRefused i.2 = true → acceptsGzip hs = false) :=
  ⟨fun data level maxOut h => Spec.gzip_roundtrip data level maxOut h,
    fun eff req mime size h => Spec.gzipApplies_requires eff req mime size h,
    fun hs i hi hg hr => Spec.acceptsGzip_refused hs i hi hg hr⟩

/-- **R23. Directory listings cannot inject markup or point elsewhere.** The page is fixed markup
around the HTML-escaped `$uri` and one row per entry not starting with `.`; a row is
`<a href="LINK">NAME</a>` and then bytes without `"`, `&`, `<`, `>`. File names are HTML-escaped
(no `<`, `>`, `"`); every link stays inside its attribute (no `"`, `&`, `<`, `>`) and is a relative
path inside the listed directory (no `:` and no `/` before the directory slash), so a file called
`javascript:alert(1)` or `//evil` stays a file name.
Source: CWE-79; RFC 3986 §4.2; nginx `autoindex`. -/
theorem R23_listing_inert :
    (∀ b, ∀ c ∈ htmlEscape b, c ≠ 60 ∧ c ≠ 62 ∧ c ≠ 34) ∧
    (∀ e : Entry, ∃ seg, (∀ c ∈ seg, c ≠ 58 ∧ c ≠ 47) ∧
      (autoindexHref e = seg ∨ autoindexHref e = seg ++ [47])) ∧
    (∀ e : Entry, ∀ c ∈ autoindexHref e, c ≠ 34 ∧ c ≠ 38 ∧ c ≠ 60 ∧ c ≠ 62) ∧
    (∀ (uri : Bytes) (es : List Entry), ∃ rows : List Bytes,
      autoindexPage uri es =
        b!"<html>\r\n<head><title>" ++ b!"Index of " ++ htmlEscape uri ++
          b!"</title></head>\r\n<body>\r\n<h1>" ++ b!"Index of " ++ htmlEscape uri ++
          b!"</h1><hr><pre><a href=\"../\">../</a>\r\n" ++ rows.flatten ++
          b!"</pre><hr></body>\r\n</html>\r\n" ∧
      ∀ row ∈ rows, ∃ e ∈ es, e.name.head? ≠ some 46 ∧ ∃ shown tail,
        row = b!"<a href=\"" ++ autoindexHref e ++ b!"\">" ++ htmlEscape shown ++ b!"</a>" ++ tail ∧
        ∀ c ∈ tail, c ≠ 34 ∧ c ≠ 38 ∧ c ≠ 60 ∧ c ≠ 62) :=
  ⟨Spec.htmlEscape_no_markup, Spec.autoindexHref_relative, Spec.autoindexHref_attr_safe,
    Spec.autoindexPage_shape⟩

/-! ## Virtual hosts and variables (nginx `server_name`) -/

/-- **R24. The server block is chosen as nginx does, and only for hosts it names.** The chosen
server is configured and listens on the request's port. If some server on that port names the
host exactly, the chosen one does. A server chosen by wildcard has a `*.dom`/`.dom` name that
matches the host (with the dot boundary: `*.example.com` does not match `evil-example.com`), and
the longest matching wildcard wins. When no server names the host (or there is no host), the
`default_server` on the port answers, else the first server on it.
Source: nginx documentation, `server_name`, "How nginx processes a request". primary-spec -/
theorem R24_server_choice (servers : List Server) (port : Nat) :
    (∀ host s, selectServer servers port host = some s →
      s ∈ servers ∧ s.listens.any (·.port == port) = true) ∧
    (∀ h s, s ∈ serversOn servers port → h ∈ s.names →
      ∃ s', selectServer servers port (some h) = some s' ∧ h ∈ s'.names) ∧
    (∀ h s, bestWildcard h (serversOn servers port) = some s →
      s ∈ serversOn servers port ∧
        ∃ p ∈ s.names, (p.head? = some 42 ∨ p.head? = some 46) ∧ nameMatches p h = true) ∧
    (∀ h s, bestWildcard h (serversOn servers port) = some s →
      ∀ s' ∈ serversOn servers port, wildScore h s' ≤ wildScore h s) ∧
    (∀ dom host, nameMatches (b!"*." ++ dom) host = true → ∃ p, host = p ++ (46 :: dom)) ∧
    (∀ host, (∀ h, host = some h →
        (∀ s ∈ serversOn servers port, h ∉ s.names) ∧ bestWildcard h (serversOn servers port) = none) →
      selectServer servers port host =
        ((serversOn servers port).find? (·.listens.any fun l => l.port == port && l.default) <|>
          (serversOn servers port).head?)) :=
  ⟨fun host s h => Spec.selectServer_port servers port host s h,
    fun h s hs hn => Spec.selectServer_exact servers port h s hs hn,
    fun h s hb => Spec.selectServer_wildcard servers port h s hb,
    fun h s hb => Spec.bestWildcard_longest h _ s hb,
    fun dom host h => Spec.nameMatches_wildcard dom host h,
    fun host hno => Spec.selectServer_fallback servers port host hno⟩

/-- **R25. `$server_name` comes from the configuration, and `$request_uri` never names a host.**
`$server_name` is the `serverName` the server sets from the chosen `server` block (its first
name). `$request_uri` is the `requestUri` the server sets from the request's `originTarget`, which
always starts with `/`: for `GET http://evil.com/x HTTP/1.1` it is `/x`. So
`return 301 https://$server_name$request_uri;` cannot be steered to a host the client names
(open redirect, cache poisoning).
Source: nginx `$server_name`, `$request_uri`; RFC 9112 §3.2.2; CWE-601. primary-spec -/
theorem R25_server_name_from_config :
    (∀ v : Vars, v.lookup b!"server_name" = some v.serverName) ∧
    (∀ v : Vars, v.lookup b!"request_uri" = some v.requestUri) ∧
    (∀ (head : Bytes) (r : Request), parseRequest head = .ok r → r.originTarget.head? = some 47) :=
  ⟨Spec.lookup_server_name, fun v => by simp [Vars.lookup],
    fun head r h => Spec.parseRequest_originTarget_rooted head r h⟩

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

/-! ## Configuration (`nginx.conf`, `nginx -t`) -/

/-- **R27. The configuration means what its text says.** If `nginx -t` accepts a configuration,
it has exactly one `http` block; its servers are the `server` blocks, in text order; each server's
locations are its `location` blocks, in text order (R4's "first matching regex" is the first in
the file); and the `auth_basic` that guards a location is the one written in that location's
block, else in its server's block, else in the `http` block (also for a request that matches no
location). A block has at most one `auth_basic`, and a server has no two locations nginx would
call duplicates (a second `location /a` used to shadow the first one's `auth_basic`). Quoted
strings decode as in nginx: `\"` and `\\` (and `\'`, `\n`, `\t`, `\r`) are escapes and any other
backslash is kept (`"^/admin/\d+"` used to lose its backslash, so the guarded regex location
never matched: fail-open).
Source: nginx documentation, `auth_basic`, `location`; nginx `src/core/ngx_conf_file.c`.
primary-spec -/
theorem R27_config_faithful :
    (∀ ds cfg w, elabConfig ds = .ok (cfg, w) →
      ∃ hd hb, httpDirs ds = [hd] ∧ hd.block = some hb ∧
        Forall2 (fun sd sv => ∃ sb, sd.block = some sb ∧
            (effective cfg.http sv defaultLocation).authBasic = (authOf sb <|> authOf hb) ∧
            Forall2 (fun ld l => ∃ lb, ld.block = some lb ∧
                (effective cfg.http sv l).authBasic = (authOf lb <|> (authOf sb <|> authOf hb)))
              (locDirs sb) sv.locations)
          (serverDirs hb) cfg.http.servers) ∧
    (∀ d sv, elabServer d = .ok sv → ∃ body, d.block = some body ∧
      Forall2 (fun c l => elabLocation c = .ok l) (locDirs body) sv.locations ∧
      (sv.locations.filterMap locKey).Nodup ∧ body.countP (·.name == b!"auth_basic") ≤ 1) ∧
    (∀ d l, elabLocation d = .ok l → ∃ body, d.block = some body ∧
      body.countP (·.name == b!"auth_basic") ≤ 1) ∧
    (∀ w rest : Bytes, takeQuoted 34 (escQ w ++ 34 :: rest) = some (w, rest)) ∧
    lex b!"\"\\d\" '\\'' \"a\\\"b\\n\" \"\\\\\" \"\\.\"" =
      .ok [.word b!"\\d", .word b!"'", .word b!"a\"b\n", .word b!"\\", .word b!"\\."] := by
  refine ⟨Spec.elabConfig_auth_faithful, ?_, ?_, Spec.takeQuoted_escaped, Spec.vector_lex_escapes⟩
  · intro d sv h
    obtain ⟨body, hb, _, hF, hN⟩ := Spec.elabServer_locations d sv h
    obtain ⟨body', _, hb', sv0, hf, _, _⟩ := elabServer_ok d sv h
    have hbb : body' = body := Option.some.inj (hb'.symm.trans hb)
    subst hbb
    exact ⟨body', hb, hF, hN, (Spec.fold_auth_at_most_once _ _ serverStep_settings body' _ sv0 hf).2⟩
  · intro d l h
    obtain ⟨body, hb, kind, uri, _, hf⟩ := elabLocation_ok d l h
    exact ⟨body, hb, (Spec.fold_auth_at_most_once _ _ (locStep_settings _) body _ l hf).2⟩

/-- **R28. Closed world: `nginx -t` refuses what the server would not enforce.** If `nginx -t`
accepts a configuration, every directive in it (at main level, in `events`, `http`, every
`server` and every `location`) is accepted where it stands: implemented and allowed there, or a
listed no-effect knob (`worker_processes`, `sendfile`, …). No unknown or misplaced directive is
skipped. The access-control and header-rewriting directives of stock nginx that are not
implemented (`allow`, `deny`, `satisfy`, `limit_except`, `if`, `rewrite`, `ssl_verify_client`,
`auth_request`, `proxy_set_header`, …) are on no no-effect list, are refused in every
block, and a configuration with one in any location is refused: an operator who writes
`deny all;` never gets a server that silently lets everyone in. Every effective `add_header` is a
token name with a legal value and never a framing field (`Content-Length`, `Transfer-Encoding`,
`Connection`), and every `error_page` code is one an error page can be shown for.
Source: CWE-1188 (insecure default), CWE-284; nginx `nginx -t`. -/
theorem R28_closed_world :
    (∀ ds cfg w, elabConfig ds = .ok (cfg, w) →
      (∀ d ∈ ds, Accepted .main d) ∧
      (∀ d ∈ ds, d.name = b!"events" → ∃ eb, d.block = some eb ∧ ∀ e ∈ eb, Accepted .events e) ∧
      ∃ hd hb, httpDirs ds = [hd] ∧ hd.block = some hb ∧ (∀ c ∈ hb, Accepted .http c) ∧
        ∀ sd ∈ serverDirs hb, ∃ sb, sd.block = some sb ∧ (∀ c ∈ sb, Accepted .server c) ∧
          ∀ ld ∈ locDirs sb, ∃ lb, ld.block = some lb ∧ ∀ c ∈ lb, Accepted .location c) ∧
    (∀ n ∈ securityNames, n ∉ silentDirectives ∧ n ∉ ignoredDirectives ∧ Known.ofName n = none) ∧
    (∀ ctx d, (d.name ∈ securityNames ∨ d.name ∈ securityRejected.map Prod.fst) →
      ¬ Accepted ctx d) ∧
    (∀ (ds : List Directive) (hd : Directive) (hb sb lb : List Directive) (sd ld c : Directive),
      hd ∈ ds → hd.name = b!"http" → hd.block = some hb →
      sd ∈ hb → sd.name = b!"server" → sd.block = some sb →
      ld ∈ sb → ld.name = b!"location" → ld.block = some lb →
      c ∈ lb → (c.name ∈ securityNames ∨ c.name ∈ securityRejected.map Prod.fst) →
      ∀ r, elabConfig ds ≠ .ok r) ∧
    (∀ ds cfg w, elabConfig ds = .ok (cfg, w) →
      ∀ sv ∈ cfg.http.servers, ∀ l, (l ∈ sv.locations ∨ l = defaultLocation) →
        (∀ e ∈ (effective cfg.http sv l).addHeaders.getD [],
          isToken e.1 = true ∧ validValue e.2 = true ∧ lowerB e.1 ∉ framingHeaders) ∧
        (∀ p ∈ (effective cfg.http sv l).errorPages.getD [], errorPageCodeOk p.1 = true)) :=
  ⟨Spec.elabConfig_closed_world, Spec.securityNames_not_ignored, Spec.classify_security,
    fun ds hd hb sb lb sd ld c h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 =>
      Spec.elabConfig_rejects_security_in_location ds hd hb sb lb sd ld c h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11,
    Spec.elabConfig_headers_ok⟩

/-! ## End to end: internal redirects and `error_page` -/

/-- **R29. Access control and confinement hold for the whole answer, across internal redirects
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
theorem R29_end_to_end (h : HttpConf) (port : Nat) (req : Request) (vars : Server → Vars)
    (users : Bytes → List (Bytes × Bytes)) (o : Bytes → Option Kind) :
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
      ∃ body, cycleFinal c.h = .simple 500 b!"text/html" body []) :=
  ⟨fun p size mtime eff err hr =>
      Spec.serveRequest_file_authorized h port req vars users o p size mtime eff err hr,
    fun a hs => Spec.serveRequest_content_authorized h port req vars users o a hs,
    Spec.serveRequest_confined h port req vars users,
    fun c np q m e => Spec.serveLoop_exhausted c np q m e⟩

/-! ## Connections (RFC 9112) -/

/-- **R30. Where a request ends is decided once, and as a front proxy decides it.** When `frame`
says a request is ready, the buffer is exactly: empty-line bytes (CR/LF, ignored before a request,
RFC 9112 §2.2), the head, the empty line that ends it (LF LF or LF CR LF; no earlier empty line
ends it), a body of exactly `Content-Length` bytes within the limit, and the rest, where the next
request starts; the head parses to the request (R1). Scanning only the newly read bytes gives the
same verdict as scanning the whole buffer. Every other verdict that answers is a refusal that
closes the connection: 431 (head too large), 413 (body over the limit), or the head's own parse
error. The connection stays open exactly when `keepalive_timeout` is not 0, the client asked for
keep-alive, the status leaves the stream in order and the response was completely framed; the
`Connection` header says what the server does (`keepalive_timeout 0` always says `close`).
Source: RFC 9112 §2.2, §6.3, §9.3, §9.6; CWE-444 (request smuggling). primary-spec -/
theorem R30_framing :
    (∀ buf k mb req hs he bs be, frame buf k mb = .ready req hs he bs be →
      let l := buf.data.toList
      l = l.take hs ++ l.extract hs he ++ l.extract he bs ++ l.extract bs be ++ l.drop be ∧
      (∀ c ∈ l.take hs, c = 10 ∨ c = 13) ∧
      (l.extract he bs = [10, 10] ∨ l.extract he bs = [10, 13, 10]) ∧
      parseRequest (l.extract hs he) = .ok req ∧
      (l.extract bs be).length = req.contentLength ∧ req.contentLength ≤ mb ∧ be ≤ buf.size ∧
      ∀ j, max hs k ≤ j → j < he → headEndAt buf j = none) ∧
    (∀ buf k mb, NoEndBefore buf k → frame buf k mb = frame buf 0 mb) ∧
    (∀ buf k mb code, (frame buf k mb).rejectCode = some code →
      code = 431 ∨ code = 413 ∨ ∃ hs he, frame buf k mb = .bad code hs he ∧
        parseRequest (buf.data.toList.extract hs he) = .error code) ∧
    (∀ ka req code complete,
      (keepAfter ka req code complete = true ↔
        ka ≠ 0 ∧ req.keepAlive = true ∧ code ∉ closesStream ∧ complete = true) ∧
      (ka = 0 → connHeader (keepAfter ka req code complete) = (b!"Connection", b!"close"))) ∧
    connHeader true = (b!"Connection", b!"keep-alive") ∧
    connHeader false = (b!"Connection", b!"close") :=
  ⟨fun buf k mb req hs he bs be h => Spec.frame_ready buf k mb req hs he bs be h,
    fun buf k mb hk => Spec.frame_incremental buf k mb hk,
    fun buf k mb code h => Spec.frame_reject buf k mb code h,
    fun ka req code complete =>
      ⟨(Spec.keepAfter_spec ka req code complete).1, (Spec.keepAfter_spec ka req code complete).2.1⟩,
    (Spec.keepAfter_spec 0 default 0 false).2.2.1, (Spec.keepAfter_spec 0 default 0 false).2.2.2⟩

/-! ## Reverse proxy, both directions (RFC 9110, RFC 9112) -/

/-- **R31. Proxy heads are unambiguous in both directions.** Towards the upstream: exactly one
`Host` (the configured upstream's); exactly one `Content-Length`, equal to the forwarded body's
length, when there is a body or the method is POST/PUT/PATCH, and none otherwise; no hop-by-hop
field and none the client names in `Connection`; one line per field, so no request splitting.
Back towards the client: no hop-by-hop, framing or proxy-set field of the upstream and none it
names in `Connection`; a `Content-Length` exactly when the upstream body's length is known, and
then exactly one, with that length; never `Transfer-Encoding` (`add_header` can add neither). The
upstream's framing is accepted only when it is unambiguous (else 502); interim 1xx answers are
never relayed; a chunked body is decoded exactly and nothing after its last chunk is relayed; a
body of known length relays exactly that many bytes, whatever reads they arrive in.
Source: RFC 9110 §7.6.1, §8.6, §15.2; RFC 9112 §6.3, §7.1; CWE-444, CWE-113. primary-spec -/
theorem R31_proxy_heads :
    (∀ host m hs n, (upstreamFields host m hs n).filter (fun f => wireName f.1 == b!"host") =
      [(b!"Host", host)]) ∧
    (∀ host m hs n,
      (upstreamFields host m hs n).filter (fun f => wireName f.1 == b!"content-length") =
        if n > 0 || needsLength m then [(b!"Content-Length", decDigits n)] else []) ∧
    (∀ hs, ∀ f ∈ forwardable hs, f ∈ hs ∧ wireName f.1 ∉ hopByHop ∧ wireName f.1 ∉ connTokens hs) ∧
    (∀ m t host hs n, (∀ c ∈ m ++ t, c ≠ 10) →
      (upstreamHead m t host hs n).count 10 = (upstreamFields host m hs n).length + 2) ∧
    (∀ hs, ∀ f ∈ relayable hs,
      f ∈ hs ∧ wireName f.1 ∉ hiddenUpstream ∧ wireName f.1 ∉ connTokens hs) ∧
    (∀ tokens date code hs fr adds keep,
      (clientFields (baseHeaders tokens date) code hs fr adds keep).filter
          (fun f => wireName f.1 == b!"content-length") =
        (match fr with | .length n => [(b!"Content-Length", decDigits n)] | _ => []) ∧
      (clientFields (baseHeaders tokens date) code hs fr adds keep).filter
          (fun f => wireName f.1 == b!"transfer-encoding") = []) ∧
    (∀ code hs fr, upstreamFraming code hs = some fr →
      (fr = .none ↔ bodyless code = true) ∧
      (∀ n, fr = .length n → headerVals hs b!"transfer-encoding" = [] ∧
        headerVals hs b!"content-length" ≠ [] ∧
        ∀ v ∈ headerVals hs b!"content-length", parseNat? v = some n) ∧
      (fr = .chunked → headerVals hs b!"content-length" = [] ∧
        (headerVals hs b!"transfer-encoding").map (fun v => lowerB (trimWS v)) = [b!"chunked"]) ∧
      (fr = .close →
        headerVals hs b!"content-length" = [] ∧ headerVals hs b!"transfer-encoding" = [])) ∧
    (∀ head code hs fr, upstreamVerdict head = .final code hs fr →
      200 ≤ code ∧ code ≤ 599 ∧ upstreamFraming code hs = some fr ∧
        ∃ fs, parseUpstreamHead head = some (code, fs) ∧ fs = hs) ∧
    (∀ (cs : List (Bytes × Bytes)) (rest : Bytes), (∀ ch ∈ cs, GoodChunk ch) →
      Dechunk.start.feed (cs.flatMap (fun ch => encodeChunk ch.1 ch.2) ++ b!"0\r\n\r\n" ++ rest) =
        (.done, cs.flatMap (·.2))) ∧
    (∀ head n cs, relayMode head (.length n) = (if head then .nothing else .exactly n) ∧
      relayCounted n cs = cs.flatten.take n) :=
  ⟨Spec.upstreamFields_host, Spec.upstreamFields_cl, Spec.forwardable_spec,
    fun m t host hs n h => Spec.upstreamHead_lf m t host hs n h, Spec.relayable_spec,
    fun tokens date code hs fr adds keep =>
      ⟨Spec.clientFields_cl tokens date code hs fr adds keep,
        Spec.clientFields_te tokens date code hs fr adds keep⟩,
    fun code hs fr h => Spec.upstreamFraming_spec code hs fr h,
    fun head code hs fr h => Spec.upstreamVerdict_final head code hs fr h,
    fun cs rest h => Spec.dechunk_exact cs rest h, Spec.relay_counted⟩

/-! ## Error answers and logs -/

/-- **R32. Error answers keep their headers, and logs cannot be forged.** Every 405 the server
sends carries `Allow: GET, HEAD`, also when an `error_page` answers it with a listing or a page;
an `error_page` file sent for an error carries that error's own headers from the location that
raised it (`WWW-Authenticate` for a 401 from `auth_basic`, `Allow` for a 405), as nginx does. In
the logs, every request byte is escaped to printable ASCII without `"`, so an access-log line is
exactly one line whatever the request line, `Referer` and `User-Agent` carry, and the
redirection-cycle error message is one printable line.
Source: RFC 9110 §11.6.1, §15.5.2, §15.5.6; nginx `error_page`, `log_format escape=default`;
CWE-117. -/
theorem R32_errors_and_logs (h : HttpConf) (port : Nat) (req : Request) (vars : Server → Vars)
    (users : Bytes → List (Bytes × Bytes)) (o : Bytes → Option Kind) :
    (∀ ct body ex, (serveRequest h port req vars users).run o = .simple 405 ct body ex →
      (b!"Allow", b!"GET, HEAD") ∈ ex) ∧
    (∀ dir uri ex, (serveRequest h port req vars users).run o = .listing dir uri 405 ex →
      (b!"Allow", b!"GET, HEAD") ∈ ex) ∧
    (∀ p size mtime eff code ex,
      (serveRequest h port req vars users).run o = .file p size mtime eff (some (code, ex)) →
      ∃ sv, ∃ np : NPath, selectServer h.servers port req.host = some sv ∧
        ex = errorExtraHeaders
          (effective h sv ((selectLocation sv.locations np.uri).getD defaultLocation)) code) ∧
    (∀ b, ∀ c ∈ logEscape b, 32 ≤ c ∧ c < 127 ∧ c ≠ 34) ∧
    (∀ peer time reqLine status sent referer ua,
      (accessLine peer time reqLine status sent referer ua).count 10 = 1 ∧
      (accessLine peer time reqLine status sent referer ua).getLast? = some 10) ∧
    (∀ uri, ∀ c ∈ cycleLogLine uri, 32 ≤ c ∧ c < 127) := by
  have hallow := Spec.serveRequest_405_allow h port req vars users o
  refine ⟨fun ct body ex hr => ?_, fun dir uri ex hr => ?_,
    fun p size mtime eff code ex hr =>
      Spec.serveRequest_errorPage_headers h port req vars users o p size mtime eff code ex hr,
    Spec.logEscape_safe, Spec.accessLine_one_line, Spec.cycleLogLine_safe⟩
  · rw [hr] at hallow; exact hallow rfl
  · rw [hr] at hallow; exact hallow rfl

/-! ## Redirects -/

/-- **R33. A `Location` comes only from the configuration or the directory slash, and stays on
this server unless the configuration says otherwise.** Routing answers with a redirect only for a
`return` with a redirect code (301, 302, 303, 307, 308), whose `Location` is its text with
variables expanded (R25: neither `$server_name` nor `$request_uri` can name a host the client
chose), or for a directory requested without its trailing slash, redirected to the same path plus
`/` (percent-encoded; R3: it starts with exactly one `/`) with the request's own query. The
`Location` header is that value as written: a path stays a relative reference (RFC 9110 §10.2.2),
so nothing from the request's `Host` reaches a `Location` unless the configuration writes `$host`
(as with nginx's `absolute_redirect off`; issue #8).
Source: RFC 9110 §10.2.2, §15.4; nginx `return`, `absolute_redirect`; CWE-601. primary-spec -/
theorem R33_redirects :
    (∀ (h : HttpConf) (sv : Server) (req : Request) (v : Vars) (np : NPath)
      (o : Bytes → Option Kind) (c : Nat) (loc : Bytes),
      (route h sv req v np).run o = .redirect c loc →
      let l := (selectLocation sv.locations np.uri).getD defaultLocation
      (∃ t, (sv.ret = some (c, some t) ∨ (sv.ret = none ∧ l.ret = some (c, some t))) ∧
        redirectCodes.contains c = true ∧ loc = expand v t) ∨
      (sv.ret = none ∧ l.ret = none ∧ c = 301 ∧
        loc = withQuery (percentEncode (np.uri ++ [47])) req.query)) ∧
    (∀ (c : ServeCtx) (np : NPath) (q : Option Bytes) (m : Bytes)
      (err : Option (Nat × List (Bytes × Bytes))) (code : Nat) (loc : Bytes),
      ∃ (body : Bytes) (hs : List (Bytes × Bytes)), hopOf c np q m err (.redirect code loc) =
        .final (.simple code b!"text/html" body ((b!"Location", loc) :: hs))) :=
  ⟨fun h sv req v np o c loc hr => Spec.route_redirect_origin h sv req v np o c loc hr,
    Spec.hopOf_redirect_location⟩

/-! ## Conditional requests (RFC 9110 §13) -/

/-- **R37. Preconditions are evaluated in the order RFC 9110 §13.2.2 gives.** For a file, the
server's answer (`fileAnswer`) is exactly the RFC's algorithm written out step by step
(`rfcFileAnswer`), for every request, size, entity tag and modification time: an unsatisfiable
range on a GET is 416 before any precondition (§13.2.1: preconditions are ignored when the answer
without them would not be 2xx); `If-Match` (strong comparison, `*` holds), or without it a valid
`If-Unmodified-Since` (the file not modified after the date), failing is 412; then
`If-None-Match` (weak comparison, `*` matches) matching is 304 for GET and HEAD and 412 otherwise;
without it, for GET and HEAD, a valid `If-Modified-Since` the file was not modified after is 304;
then `If-Range` decides whether the range is sent. Dates are read in all three HTTP-date formats,
and every date the server writes reads back as its instant. The status of a file response is this
answer's. A 304 carries the `Last-Modified`, entity tag, `Vary` and `add_header` fields its 200
carries: the weak tag,
and `Vary: Accept-Encoding` under `gzip_vary on`, when the 200 would be compressed. A `return`
text or listing answered 200 has no validators: an `If-Match` without `*` is 412,
`If-None-Match: *` is 304 for GET and HEAD (412 otherwise), the date fields are ignored, and
everything else is answered as before.
Not covered: proxied answers are not evaluated (they are forwarded, §13.2.1); answers other than
200 ignore preconditions; entity-tag lists are split at every comma, so a tag that contains a
comma never matches; `If-Modified-Since` is the RFC's "not modified since" (nginx's
`if_modified_since before`), not nginx's default exact comparison.
Source: RFC 9110 §5.6.7, §8.8.3.2, §13.1.1–§13.1.5, §13.2.1, §13.2.2, §15.4.5. primary-spec -/
theorem R37_preconditions :
    (∀ (req : Request) (size : Nat) (tag : Bytes) (lm : Int),
      fileAnswer req size tag lm = rfcFileAnswer req size tag lm) ∧
    (∀ t : Int, 0 ≤ t → t < 253402300800 → parseHttpDate (httpDate t) = some t) ∧
    parseHttpDate b!"Sun, 06 Nov 1994 08:49:37 GMT" = some 784111777 ∧
    parseHttpDate b!"Sunday, 06-Nov-94 08:49:37 GMT" = some 784111777 ∧
    parseHttpDate b!"Sun Nov  6 08:49:37 1994" = some 784111777 ∧
    (∀ (req : Request) (mime : Bytes) (size : Nat) (mtime now : Int) (tag : Bytes),
      (fileResponse req mime size mtime now tag).status =
        match fileAnswer req size tag (lastModified mtime now) with
        | .whole => 200 | .part _ _ => 206 | .unsat => 416 | .notModified => 304 | .failed => 412) ∧
    (∀ (types : List (Bytes × Bytes)) (req : Request) (path : Bytes) (size : Nat) (mtime now : Int)
      (eff : Settings) (hs : List (Bytes × Bytes)) (body : Option (Nat × Nat)),
      filePlan types req path size mtime now eff none = .plain 304 hs body →
      ∃ mime, let gz := gzipApplies eff req mime size
        body = none ∧
        fileAnswer req size (fileTag gz size mtime) (lastModified mtime now) = .notModified ∧
        (b!"ETag", fileTag gz size mtime) ∈ hs ∧
        (b!"Last-Modified", httpDate (lastModified mtime now)) ∈ hs ∧
        (∀ f ∈ fileVary gz (eff.gzipVary.getD false), f ∈ hs) ∧
        ∀ f ∈ addFor (eff.addHeaders.getD []) 200, f ∈ hs) ∧
    (∀ (size : Nat) (mtime : Int) (vary : Bool),
      fileTag true size mtime = weakEtag (etag size mtime) ∧ fileTag false size mtime = etag size mtime ∧
      fileVary false vary = [] ∧ (fileVary true vary = [(b!"Vary", b!"Accept-Encoding")] ↔ vary = true)) ∧
    (∀ (m : Bytes) (hs : List (Bytes × Bytes)),
      preconditions m hs none none =
        if (match header? hs b!"if-match" with
            | some v => (tagList v).contains b!"*" | none => true) = false then .failed
        else if (match header? hs b!"if-none-match" with
            | some v => (tagList v).contains b!"*" | none => false) then
          (if m == b!"GET" || m == b!"HEAD" then .notModified else .failed)
        else .proceed) ∧
    (∀ (h : HttpConf) (req : Request),
      (∀ ct body ex, condFinal h req (.simple 200 ct body ex) =
        match preconditions req.method req.headers none none with
        | .proceed => .simple 200 ct body ex
        | .notModified => .simple 304 ct [] ex
        | .failed => errorFinal h 412 []) ∧
      (∀ dir uri ex, condFinal h req (.listing dir uri 200 ex) =
        match preconditions req.method req.headers none none with
        | .proceed => .listing dir uri 200 ex
        | .notModified => .simple 304 b!"text/html" [] ex
        | .failed => errorFinal h 412 []) ∧
      (∀ p size mtime eff err, condFinal h req (.file p size mtime eff err) = .file p size mtime eff err) ∧
      (∀ code ct body ex, code ≠ 200 →
        condFinal h req (.simple code ct body ex) = .simple code ct body ex)) :=
  ⟨Spec.fileAnswer_rfc, fun t h0 h1 => Spec.parseHttpDate_httpDate t h0 h1,
    Spec.vector_http_date_formats.1, Spec.vector_http_date_formats.2.1,
    Spec.vector_http_date_formats.2.2.1, Spec.fileResponse_status,
    fun types req path size mtime now eff hs body h =>
      Spec.filePlan_304 types req path size mtime now eff hs body h,
    Spec.fileTag_fileVary, Spec.preconditions_none, Spec.condFinal_spec⟩

/-! ## HTTPS names, and small framing rules -/

/-- **R38. The certificate's server answers, or the answer is 421; and four small rules.** On a
TLS connection, when the server whose certificate was sent (the one the SNI name selects, or the
port's default without SNI; the shell picks the certificate with the same `certServer`) is not the
server the request's host selects, the answer is 421 Misdirected Request, whatever the file system
says; an `https://` target on a connection without TLS is 421 too. Plain HTTP is otherwise
answered exactly as before (`serveRequest`, with the preconditions of R37). Every
`Last-Modified` a file answer carries is `lastModified mtime now`: the file's time, or the
response time if that is in the future, never later than `now` (the shell uses one clock reading
for `now` and `Date`). A 205 carries `Content-Length: 0` and no content. `Range` is only for GET:
any other method (HEAD included) gets the whole file. A head over `maxHead` is answered 414 exactly
when its request line has no line feed within its first `maxTarget + 1` bytes (the target is what
is too long), else 431 (the shell answers `frame`'s `tooLarge` with `tooLargeCode`). Absolute-form
`https://` targets are accepted like `http://` ones, their authority being the host.
Not covered: the certificate's server and the host's are compared as servers, so two names of one
server never conflict, and a certificate is assumed to cover its server's names (the
configuration's job); a request without a host (HTTP/1.0 without `Host`) is never 421; an
`http://` target over TLS is served.
Source: RFC 9110 §7.4, §8.8.2.1, §14.2, §15.3.6, §15.5.20; RFC 9112 §3, §3.2.2. primary-spec -/
theorem R38_misdirected_and_small :
    (∀ (h : HttpConf) (port : Nat) (sni : Option Bytes) (host : Bytes) (req : Request)
      (vars : Server → Vars) (users : Bytes → List (Bytes × Bytes)) (o : Bytes → Option Kind),
      req.host = some host →
      (certServer h.servers port sni).map (·.idx) ≠ (selectServer h.servers port (some host)).map (·.idx) →
      (answerRequest h port true sni req vars users).run o = errorFinal h 421 []) ∧
    (∀ (h : HttpConf) (port : Nat) (sni : Option Bytes) (host : Bytes) (req : Request)
      (vars : Server → Vars) (users : Bytes → List (Bytes × Bytes)) (o : Bytes → Option Kind),
      req.host = some host →
      (certServer h.servers port sni).map (·.idx) = (selectServer h.servers port (some host)).map (·.idx) →
      (answerRequest h port true sni req vars users).run o =
        condFinal h req ((serveRequest h port req vars users).run o)) ∧
    (∀ (h : HttpConf) (port : Nat) (sni : Option Bytes) (req : Request)
      (vars : Server → Vars) (users : Bytes → List (Bytes × Bytes)) (o : Bytes → Option Kind),
      isPrefixB b!"https://" (lowerB req.target) = true →
      (answerRequest h port false sni req vars users).run o = errorFinal h 421 []) ∧
    (∀ (h : HttpConf) (port : Nat) (sni : Option Bytes) (req : Request) (vars : Server → Vars)
      (users : Bytes → List (Bytes × Bytes)) (o : Bytes → Option Kind),
      isPrefixB b!"https://" (lowerB req.target) = false →
      (answerRequest h port false sni req vars users).run o =
        condFinal h req ((serveRequest h port req vars users).run o)) ∧
    (∀ (req : Request) (mime : Bytes) (size : Nat) (mtime now : Int) (tag v : Bytes),
      (b!"Last-Modified", v) ∈ (fileResponse req mime size mtime now tag).headers →
      v = httpDate (lastModified mtime now)) ∧
    (∀ mtime now : Int, lastModified mtime now ≤ now ∧ (mtime ≤ now → lastModified mtime now = mtime)) ∧
    (∀ head pre ct body post, simpleWire head 205 pre ct body post =
      renderHead 205 (pre ++ [(b!"Content-Length", b!"0")] ++ post)) ∧
    (∀ (req : Request) (size : Nat), req.method ≠ b!"GET" → rangeFor req size = .full) ∧
    (∀ buf : ByteArray, (tooLargeCode buf = 414 ∨ tooLargeCode buf = 431) ∧
      (tooLargeCode buf = 414 ↔ ∀ j, skipNL buf 0 ≤ j → j ≤ skipNL buf 0 + maxTarget →
        j < buf.size ∧ buf.get! j ≠ 10)) ∧
    (∀ r, absoluteRest (b!"http://" ++ r) = some r ∧ absoluteRest (b!"https://" ++ r) = some r) ∧
    (∀ t rest, t.length ≤ maxTarget → t.all targetByteOk = true → t.head? ≠ some 47 →
      absoluteRest t = some rest → hostOk (splitFirst 47 rest).1 = true →
      ∃ p q, parseTarget t = .ok (some (hostName (splitFirst 47 rest).1), p, q)) ∧
    (parseRequest b!"GET https://a.example/x?y HTTP/1.1\r\nHost: b.example").toOption.map
      (fun r => (r.host, r.path, r.originTarget)) = some (some b!"a.example", b!"/x", b!"/x?y") :=
  ⟨fun h port sni host req vars users o hh hd =>
      Spec.answerRequest_misdirected h port true sni req vars users
        (Spec.misdirected_tls h.servers port sni host req hh hd) o,
    fun h port sni host req vars users o hh hs =>
      Spec.answerRequest_tls_same h port sni host req vars users hh hs o,
    fun h port sni req vars users o ht =>
      Spec.answerRequest_misdirected h port false sni req vars users
        (Spec.misdirected_https_plain h.servers port sni req ht) o,
    fun h port sni req vars users o ht => Spec.answerRequest_plain h port sni req vars users ht o,
    fun req mime size mtime now tag v hv => Spec.fileResponse_lastModified req mime size mtime now tag v hv,
    Spec.lastModified_le, Spec.simpleWire_205, Spec.rangeFor_get, Spec.tooLargeCode_spec,
    Spec.absoluteRest_schemes, Spec.parseTarget_absolute, Spec.vector_https_absolute_form.1⟩

end LeanNginx.Requirements
