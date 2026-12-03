# What leannginx does not do yet (HTTP standard)

RFC 9110 and RFC 9112 are the two documents that define HTTP/1.1. They contain 289 hard rules
("MUST" / "MUST NOT"). 168 of them apply to a web server and reverse proxy like leannginx; the
rest are about browsers, caches or forward proxies. leannginx follows 167 of the 168: 116 of them
are backed by a proof, 51 are implemented and tested but not proved. This page lists the one rule
it does not follow, and the places where it follows a rule only in part. None of them lets a
visitor read a protected file. The full list, rule by rule, is in
[rfc-coverage.md](rfc-coverage.md).

## The proxy talks HTTP/1.0 to the backend

**Affects:** nothing a visitor sees. **Safe:** yes.

A proxy is supposed to write its own HTTP version in the requests it forwards. leannginx writes
`HTTP/1.0`, as nginx does by default (`proxy_http_version 1.0`), because it opens one connection
per request and wants the backend to close it. Its `Via` entry names the version the client used.

*RFC 9112 §2.3*

## A `HEAD` with a byte range gets the whole file's headers

**Affects:** download tools that probe with `HEAD`. **Safe:** yes.

Ranges are defined only for `GET`, so leannginx ignores `Range` on a `HEAD` and answers `200`
with the full length. A `GET` with the same range gets `206` with the part's length. Another rule
says the `Content-Length` of a `HEAD` answer must be the one the `GET` would send, so the two rules pull against
each other here; leannginx follows the first, and the proof about `HEAD` answers is stated only for
requests without `Range`.

*RFC 9110 §8.6, §9.3.2, §14.2*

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

*RFC 9110 §5.3, §11.6.1, §15.5.2*

## Backend answers are read more leniently than requests

**Affects:** only misbehaving backends. **Safe:** yes for the visitor.

Requests from visitors are read strictly, and that is proved (chunked bodies included). The
chunked bodies that backends send back are decoded with an older, more lenient decoder that, for
example, accepts a bare line feed where a carriage return and line feed belong. A backend is
configured by the operator, so this matters only when the backend itself is broken.

*RFC 9112 §7.1*
