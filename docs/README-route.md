# Proposed README / page text (branch fix/route)

Text for README.md and pages/leannginx.md after the location-selection, regex and auth fixes of
the 2026-12-11 review (findings 1, 2, 6; R4, R5, R6, R14, R15, R16, R39). Nothing here is
integrated yet; each block says what it replaces.

## README.md, requirements table

Replace the R4–R6 row with:

| R4–R6 | The location is chosen exactly by nginx's documented algorithm: `selectLocation` equals `nginxSelect` (exact `=` ends the search; longest prefix remembered, used at once if `^~`; else the first matching regex in text order; else the remembered prefix) for every configuration and URI; exact wins; the regex matcher is exact, and the PCRE translation is proved for anchors (PCRE's `$`), alternation, literals, `~*`, classes; every regex has at most 10,000 nodes, and the matcher only ever holds one of an explicit finite list of states per pattern, so its work per byte is bounded by a constant of the pattern |

Replace the R14–R16 row with:

| R14–R16 | A file is served only by the location *chosen for the URI*, and only if that location's `auth_basic` passed; no content without access. nginx lets a regex location win over a plain prefix (`location /vault/ { auth_basic … }` + `location ~ \.png$ { }` serves `/vault/x.png` without a password, in nginx too): `nginx -t` warns about every such pair, and without a warning a regex location answering under a plain prefix refuses whatever that prefix refuses. Credentials are accepted exactly by nginx's rule for `$5$` hashes (the user file's first line for the user wins, the file read line by line in order; glibc's rounds bounds; any other hash format lets nobody in), SHA-256-crypt checked by the kernel on Drepper's vector, a bounded buffer |

## README.md, "What's proved"

Replace the *Locations* bullet with:

- *Locations:* `selectLocation` is nginx's documented search, `nginxSelect`, written step by step
  from the nginx `location` documentation in `SpecRouting.lean` (`selectLocation_eq_nginxSelect`,
  equality for every list of locations and URI). So the selected location matches, an exact match
  always wins, a selected prefix is the longest, a selected regex is the first matching one, a
  `^~` longest prefix beats every regex, and some location is chosen whenever one matches
  (`selectLocation_total`). The selected server listens on the request's port.

Replace the *Regex* bullet with:

- *Regex:* the matcher accepts a URI exactly when the URI is in the regex's language
  (`regexMatches_iff`, against the textbook inductive definition). It works by derivatives, so it
  never backtracks, and `mkAlt` keeps derivatives in a normal form, so the matcher's state after
  any input is one of an explicit finite list computed from the pattern (`regex_finite_states`,
  Brzozowski's theorem for this normal form): the work per byte is bounded by a constant of the
  pattern, whatever the URI. The constant can be exponential in the pattern's size.

Add to the *Authorization* bullet:

  The check that applies is the chosen location's. A regex location that can match a URI under a
  plain prefix location with `auth_basic` or `deny` makes `nginx -t` warn unless it refuses at
  least the same requests (same user file, same `allow`/`deny` list); without a warning, every URI
  under such a prefix is answered by a location written for that path or by a regex location that
  refuses whatever the prefix refuses (`regexShadows_sound`, `elabConfig_no_shadow`). Write
  `location ^~ /vault/` to keep regexes out entirely, as hackme.click does.

## README.md, list of bugs found (append)

- (2026-12-11 review) R4 only said that the chosen location was a valid one: a `selectLocation`
  that never chose a plain prefix location (dropping every `location /admin/ { auth_basic … }`)
  satisfied it. R4 is now equality with nginx's documented algorithm.
- (2026-12-11 review) a regex location without `auth_basic` took URIs from a plain prefix location
  with it (`/vault/x.png`), silently, as in nginx; `nginx -t` now warns.

## pages/leannginx.md

Replace the "Regex denial of service" row's third column with:

the matcher never backtracks, is proved to accept exactly the regex's language, and is proved to
hold one of finitely many states per pattern, so the work per byte is bounded by a constant of the
pattern (which can be large for a large, ambiguous operator-written regex; patterns are capped at
10,000 nodes)

Replace the R4–R6 and R14–R16 rows with the README rows above (the page's shorter wording is fine
if it keeps "chosen for the URI" and the `nginx -t` warning).

Wherever the page or README says "a file is served only by the location whose `auth_basic`
passed", write "a file is served only by the location chosen for the URI, and only if its
`auth_basic` passed; a regex location can take URIs from a plain prefix location, as in nginx, and
`nginx -t` warns when it would skip that location's protection".

## Not changed here (other branches)

- The client address for `allow`/`deny` is set by `Main.serveConn` from `getPeerName`
  (`Main.clientOf`), outside the proofs (R39 says so). Moving `clientOf` into the pure layer is
  for the shell branch.
- Which user file a location gets (`env.users.lookup path` in `Main.handle`) is also in the shell.
