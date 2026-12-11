# What leannginx does not do yet (HTTP standard)

<!-- rfc-counts -->
RFC 9110 and RFC 9112 are the two documents that define HTTP/1.1. They contain 289 hard rules ("MUST" / "MUST NOT"). 179 of them apply to a web server and reverse proxy like leannginx; the rest are about browsers, caches or forward proxies. leannginx follows 173 of the 179 in full: 142 of them are backed by a proof, 31 are implemented and tested but not proved. This page lists the 6 it does not follow or follows only in part, and a few places where a proof covers less than the rule. None of them lets a visitor read a protected file. The full list, rule by rule, is in [rfc-coverage.md](rfc-coverage.md).
<!-- /rfc-counts -->

## The proxy talks HTTP/1.0 to the backend

**Affects:** nothing a visitor sees. **Safe:** yes.

A proxy is supposed to write its own HTTP version in the requests it forwards. leannginx writes
`HTTP/1.0`, as nginx does by default (`proxy_http_version 1.0`), because it opens one connection
per request and wants the backend to close it. Its `Via` entry names the version the client used.

*RFC 9112 §2.3*

## `If-Range` with a date relies on the client's clock rule

**Affects:** resuming downloads of files changed within the last second. **Safe:** yes.

A date in `If-Range` counts only when it equals the file's `Last-Modified` and that time is at
least one second before the response's `Date` (a strong validator); otherwise the whole file is
sent. That is the origin server's half of the rule. The other half, that a client sends a date
only when it got it at least a second after the modification, is the client's duty, and the
server cannot check it.

*RFC 9110 §8.8.2.2, §13.1.5*

## Old date formats and unusual entity tags

**Affects:** caching with very old clients. **Safe:** yes, content is always right.

Dates in the obsolete RFC 850 format have a two-digit year. leannginx reads them as 1970–2069
instead of relative to its clock; that meets the rule until 2070. The proof that dates read back
correctly covers the modern format; the two old formats are checked on examples. An entity tag
that itself contains a comma is split at that comma in `If-Match`/`If-None-Match` lists (leannginx
never makes such tags).

*RFC 9110 §5.6.7, §8.8.3*

## Rules the configuration can break

**Affects:** sites whose configuration does this. **Safe:** yes.

- A `return 401` written in the configuration sends no `WWW-Authenticate` challenge, though every
  401 should carry one (`auth_basic` 401s always do). nginx behaves the same way.
- `add_header` can repeat a field the server already sends, such as `Content-Type` or `Date`.
  The configuration check refuses only fields that would break framing.
- On a proxied 2xx or 3xx answer, an `add_header` line for `Allow`, `WWW-Authenticate` or `Vary`
  is added after the backend's own lines, which changes those fields; `add_header Vary *` is not
  refused. A proxy should leave these fields as the backend sent them.
- `proxy_set_header Authorization …` replaces or removes the client's credentials on the way to
  the backend. A proxy should not change them.
- `proxy_set_header Host …` replaces the `Host` the backend gets, so it no longer names the
  `proxy_pass` address the request is sent to (R36 proves which value is sent).

*RFC 9110 §5.3, §10.2.1, §11.6.1, §11.6.2, §12.5.5, §15.5.2; RFC 9112 §3.2*

## The reverse proxy behaves like nginx's, not like a forwarding proxy

**Affects:** backends that rely on the client's exact `Host` or path. **Safe:** yes.

Some proxy rules are written for a proxy that forwards a client's request unchanged. leannginx's
proxy is a gateway in front of a backend, and it does what nginx does instead:

- The backend gets the `Host` from the `proxy_pass` address (or from `proxy_set_header Host`),
  not the client's host name.
- The path is decoded once, normalised and re-encoded strictly, and the location's prefix is
  replaced when `proxy_pass` has a URI part (R17). nginx forwards the client's raw path.
- Forwarded requests carry `Via`; forwarded responses do not (nginx adds none either).
- An HTTP/1.0 client that asks for `Connection: keep-alive` keeps its connection. The problem
  that rule guards against (an old proxy forwarding `Keep-Alive`) cannot come from leannginx: it
  never forwards `Connection` or the fields it names (R31).

*RFC 9110 §7.6.3, §7.7; RFC 9112 §9.3*

## A cut-short chunked backend body is not marked as incomplete

**Affects:** clients of a backend that breaks off a chunked answer. **Safe:** yes.

Backend chunked bodies are decoded with the same strict decoder as requests (R34, R42c), and the
client gets the data without a length: the connection is closed at the end. If the backend stops
in the middle, or sends bad chunk framing, the client sees the connection close and cannot tell
that the answer was cut short. A backend answer with `Content-Length` that is cut short leaves the
client short of the announced length, which the client can see.

*RFC 9112 §8*
