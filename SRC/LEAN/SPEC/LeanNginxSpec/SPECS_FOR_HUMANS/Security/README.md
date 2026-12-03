# Security

What the proofs guarantee about attacks on the server: who may see what, what a request can
reach on disk, and how requests, headers and redirects can (not) be forged. Unless a statement
says otherwise, it holds for every configuration, every request and every state of the disk.

## Proved here

| File | Specs |
|---|---|
| `AccessControl.lean` | R29 (end to end, across internal redirects and `error_page`), R14, R15, R16 |
| `PathTraversal.lean` | R7, R3, R13 |
| `RequestSmuggling.lean` | R1, R30 |
| `HeaderInjection.lean` | R2, R18 |
| `ReverseProxy.lean` | R17, R31 |
| `OpenRedirects.lean` | R33, R25 |
| `ListingPages.lean` | R23 |
| `RefusedDirectives.lean` | R28 |
| `ErrorAnswersAndLogs.lean` | R32 |

The requirements are a formal reading of the RFCs, the nginx documentation and the CWE entries
each one cites. They are proved about the pure layer the server runs (`CODE/LeanNginx`).

## Not proved (open obligations)

- **The IO shell, `CODE/Main.lean`, is not verified.** It moves bytes and asks the pure layer for
  every decision, but socket I/O, timeouts (read deadlines, `send_timeout`, proxy timeouts), the
  TLS handshake (LeanTLS), worker processes, `include` expansion, the small-file cache and filling
  in the request's variables (`$request_uri`, `$host`, `$remote_addr`, `$server_name`) are trusted.
  Reason: there is no model of sockets, the clock or the operating system in Lean.
- **The disk is modelled as a function of path bytes.** Symbolic links inside a served directory
  are followed, and a file can change between the `stat` and the read. On a case-insensitive file
  system the shell enforces exact names below configured `root`/`alias` directories only.
  Reason: the operating system's file semantics are outside the model.
- **Header values from outside the pure layer** (the `Date` value, and the values of relayed
  upstream fields) are only cleaned by `renderHead` (R18), not checked against their meaning.
- **Not implemented, so not claimed:** IP-based access control (`allow`/`deny`), `satisfy`,
  `limit_except`, `if`, `rewrite`, client certificates and the other directives listed in R28.
  They are refused by `lnginx -t` rather than ignored (R28).
- **Regex:** groups, other quantifiers and refused escapes are pinned by test vectors, not by a
  theorem against PCRE's semantics.
- **Denial of service:** no proof bounds the total work for a request (see `Stability/README.md`).
- **The examples in the VeriApps template** ("nobody can connect from outside the local
  computer", "no information leaves the computer") do not apply: this is a network server.
- **Trusted base:** the Lean kernel and compiler, the C shim `SRC/LEAN/c/reuseport.c`, libuv, and
  the LeanTLS and lean-zip libraries. R22's gzip round trip also trusts lean-zip's `bv_decide`
  proofs (Lean's compiled LRAT checker), the only axioms beyond `propext`, `Classical.choice` and
  `Quot.sound` (see `Correctness/README.md`).
