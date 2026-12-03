# Privacy

What the proofs guarantee about what the server reveals.

## Proved here

| File | Specs |
|---|---|
| `Disclosure.lean` | R8 (files outside the served directory cannot change the answer), R11 (no directory listing unless `autoindex on`) |

Related guarantees in `Security/`: R7 (nothing outside the location's directory is sent or
listed), R14, R15 and R29 (no content without a passed password check).

## Not proved (open obligations)

- **Logs.** The access log records, for every request, the client's address, the request line,
  the status, the `Referer` and the `User-Agent`, in the file the configuration names, as nginx
  does. R32 proves only that each log line is one line of printable ASCII; nothing limits what is
  logged. Reason: logging this is the intended behaviour of an nginx-compatible server.
- **Symbolic links** inside a served directory are followed (the disk is modelled as a function of
  path bytes), so a link pointing outside the tree can reveal a file there. Reason: the model has
  no notion of links.
- **Timing.** No proof says that response times reveal nothing (for example whether a file
  outside the tree exists, or how a password compares). Reason: timing is outside the model.
- **Upstream responses** are relayed with the upstream's own fields (except hop-by-hop, framing
  and hidden ones, R31); what an upstream reveals is up to the upstream.
