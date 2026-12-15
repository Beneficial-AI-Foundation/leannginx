# What leannginx does not do yet (HTTP standard)

<!-- rfc-counts -->
RFC 9110 and RFC 9112 are the two documents that define HTTP/1.1. They contain 289 hard rules ("MUST" / "MUST NOT"). 183 of them apply to a web server and reverse proxy like leannginx; the rest are about browsers, caches or forward proxies. leannginx follows 179 of the 183 in full: 177 of them are backed by a proof, 2 are implemented and tested but not proved. This page lists the 4 it does not follow or follows only in part, and a few places where a proof covers less than the rule. None of them lets a visitor read a protected file. The full list, rule by rule, is in [rfc-coverage.md](rfc-coverage.md).
<!-- /rfc-counts -->

## `If-Range` with a date relies on the client's clock rule

**Affects:** resuming downloads of files changed within the last second. **Safe:** yes.

A date in `If-Range` counts only when it equals the file's `Last-Modified` and that time is at
least one second before the response's `Date` (a strong validator); otherwise the whole file is
sent. That is the origin server's half of the rule. The other half, that a client sends a date
only when it got it at least a second after the modification, is the client's duty, and the
server cannot check it.

*RFC 9110 §8.8.2.2, §13.1.5*

## Old date formats: a fixed century window

**Affects:** nothing before 2070. **Safe:** yes, content is always right.

All three date formats are read (R49). Dates in the obsolete RFC 850 format have a two-digit
year; leannginx reads them as 1970–2069 instead of relative to its clock, which meets the rule
("never more than 50 years in the future") for every clock from 2019 to 2069. The proof that
dates read back covers the modern format; the two old formats are checked on examples.

*RFC 9110 §5.6.7*

## Rules the configuration can break

**Affects:** sites whose configuration does this. **Safe:** yes.

- A `return 401` (or `limit_req_status 401`, `try_files … =401`) written in the configuration
  would send no `WWW-Authenticate` challenge, as in nginx; `lnginx -t` refuses it (R72). Only a
  `try_files` code taken from a variable can come to 401, and it is answered 500.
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
