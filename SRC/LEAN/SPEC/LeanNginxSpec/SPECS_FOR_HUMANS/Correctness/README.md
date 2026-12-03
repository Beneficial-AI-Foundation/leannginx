# Correctness

What the proofs guarantee about the server doing what nginx and the HTTP RFCs say. The
requirements are a formal reading of the documents they cite, not the documents themselves.

## Proved here

| File | Specs |
|---|---|
| `Locations.lean` | R4 (nginx's location order), R5 (an exact location wins), R6 (regexes mean what they say) |
| `ServingFiles.lean` | R9 (`root`), R10 (`alias`), R12 (`try_files $uri $uri/`) |
| `VirtualHosts.lean` | R24 (server block choice) |
| `Responses.lean` | R19 (framing and status codes), R21 (304 Not Modified), R22 (gzip), R26 (small RFC MUSTs) |
| `Configuration.lean` | R27 (the configuration means what its text says) |

R22's first part (gzip decompression inverts compression) is lean-zip's theorem; lean-zip proves
some bit-vector lemmas with `bv_decide`, so R22 also trusts Lean's compiled LRAT checker. This is
the only spec with axioms beyond `propext`, `Classical.choice` and `Quot.sound`;
`SRC/packaging/check_axioms.py` allows those `bv_decide` axioms for R22 only.

## Not proved (open obligations)

- **The HTTP standard as a whole.** RFC 9110 and 9112 have 160 MUST-level rules that apply to a
  server and reverse proxy; 48 are backed by a proof, 86 are implemented and tested but not
  proved, 26 are not followed (chunked request bodies are refused with 411, `Via`/`Max-Forwards`
  are not handled, …). See `docs/gaps.md` and `docs/rfc-coverage.md`.
- **Not implemented, and not claimed:** `If-Match`/`If-Unmodified-Since` (412), trailing wildcard
  and regex server names (refused by `lnginx -t`), listen-address based server selection (port
  only), regex captures. An `error_page` hop is a GET (HEAD stays HEAD).
- **Configuration:** every directive `lnginx -t` accepts is implemented or a listed no-effect knob
  (R28), but that each accepted directive *behaves* as in nginx is proved only where a requirement
  says so (R27: `auth_basic`, the location list, quoted strings). `include` is expanded by the
  shell, unverified.
- **Regex translation:** proved for anchors, alternation, literals, case folding, repetition and
  classes (R6); groups and other quantifiers are pinned by test vectors only.
- **The IO shell** sends what the pure layer decides; that it sends exactly those bytes is not
  proved.
