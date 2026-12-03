import SPEC.LeanNginxSpec.Vocabulary
import SPEC.LeanNginxSpec.SPECS_FOR_HUMANS.Security.AccessControl
import SPEC.LeanNginxSpec.SPECS_FOR_HUMANS.Security.PathTraversal
import SPEC.LeanNginxSpec.SPECS_FOR_HUMANS.Security.RequestSmuggling
import SPEC.LeanNginxSpec.SPECS_FOR_HUMANS.Security.HeaderInjection
import SPEC.LeanNginxSpec.SPECS_FOR_HUMANS.Security.ReverseProxy
import SPEC.LeanNginxSpec.SPECS_FOR_HUMANS.Security.OpenRedirects
import SPEC.LeanNginxSpec.SPECS_FOR_HUMANS.Security.ListingPages
import SPEC.LeanNginxSpec.SPECS_FOR_HUMANS.Security.RefusedDirectives
import SPEC.LeanNginxSpec.SPECS_FOR_HUMANS.Security.ErrorAnswersAndLogs
import SPEC.LeanNginxSpec.SPECS_FOR_HUMANS.Privacy.Disclosure
import SPEC.LeanNginxSpec.SPECS_FOR_HUMANS.Stability.Bounds
import SPEC.LeanNginxSpec.SPECS_FOR_HUMANS.Correctness.Locations
import SPEC.LeanNginxSpec.SPECS_FOR_HUMANS.Correctness.ServingFiles
import SPEC.LeanNginxSpec.SPECS_FOR_HUMANS.Correctness.VirtualHosts
import SPEC.LeanNginxSpec.SPECS_FOR_HUMANS.Correctness.Responses
import SPEC.LeanNginxSpec.SPECS_FOR_HUMANS.Correctness.Configuration

/-!
# leannginx: the requirements (SPEC)

The files under `SPECS_FOR_HUMANS` are the contract: 33 requirements, R1–R33, sorted into
Security, Privacy, Stability and Correctness. It is short on purpose: a person should be able to
read it in an afternoon and decide whether these are the right promises for a web server that
faces the internet. Everything else in the repository (about 15,000 lines of implementation and
proofs) does not need that reading, because Lean checks it against these statements on every
build. The requirements are a formal reading of the RFCs and the nginx documentation, not the
documents themselves; each says which section it reads.

How to read a requirement:

* **The first paragraph** (after `PRIMARY SPEC`) says what is proved for a reader who is not a
  programmer; it is the text of `specs.csv` and of the certificate.
* **The second paragraph** says the same for an engineer, with its source: an RFC section, the
  nginx documentation, or a known attack class (CWE).
* **The Lean statement** (`def Rn_… : Prop`) says it exactly. It is written out in full, in terms of
  the pure functions the server runs (`parseRequest`, `normalizePath`, `selectLocation`, `route`,
  `routeAuth`, `serveRequest`, `frame`, `elabConfig`, `renderHead`, `simpleWire`, …), so it can be
  read without opening the specification.
* **The proof** is the theorem of the same name in `PROOF/LeanNginxProofs/<Group>.lean`, typed by
  the spec. It cites theorems of the specification (`PROOF/LeanNginx/Spec.lean`, `SpecConfig.lean`,
  `SpecCore.lean`, `SpecServe.lean`, `SpecAuthRegex.lean`, all in namespace `LeanNginx.Spec`, with
  their conformance vectors). If a definition changes so that a requirement no longer holds, the
  build fails there.

Requirements quantify over *every* configuration, request, credential and file-system state
(`o : Bytes → Option Kind` answers each `stat` question; the theorems hold for every answer).

Vocabulary used in the statements (defined in the code, or in `Vocabulary.lean` when it is used
only to state them):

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
answer hands out. `closesStream` – statuses after which the connection is closed. `NoEndBefore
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
4. **Not implemented, and not claimed:** `If-Match`/`If-Unmodified-Since` (412); trailing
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
   The axiom audit (`PROOF/LeanNginx/Audit.lean`, and `SRC/packaging/check_axioms.py` for the names in `specs.csv`) shows that every theorem rests only on `propext`,
   `Classical.choice` and `Quot.sound` (plus lean-zip's `bv_decide` axioms for R22's round trip).
-/
