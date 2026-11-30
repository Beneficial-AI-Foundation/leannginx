# What leannginx does not do yet (HTTP standard)

RFC 9110 and RFC 9112 are the two documents that define HTTP/1.1. They contain 289 hard rules
("MUST" / "MUST NOT"). 160 of them apply to a web server and reverse proxy like leannginx; the
rest are about browsers, caches or forward proxies. leannginx follows 134 of the 160: 48 of them
are backed by a proof, 86 are implemented and tested but not proved. The 26 it does not follow
fall into five groups. None of them lets a visitor read a protected file; each entry says what it
does affect. The full list, rule by rule, is in [rfc-coverage.md](rfc-coverage.md).

## Uploads sent in chunks are refused

**Affects:** compatibility. **Safe:** yes.

A client can send a request body without saying its size up front, in pieces ("chunked"). The
standard says every server must understand this. leannginx refuses such requests with
`411 Length Required` and closes the connection, and the standard asks for `400` in that case.
Browsers and `curl` send the size for ordinary uploads, so this mostly hits streaming clients and
some APIs. Refusing is the cautious choice: a server that half-understands chunked bodies is how
request smuggling happens. Related: a chunked answer from an old HTTP/1.0 backend is decoded as
chunked instead of being treated as broken.

*RFC 9112 §6.1, §6.3, §7.1*

## The reverse proxy skips some proxy manners

**Affects:** misconfigurations, debugging. **Safe:** yes, except the loop.

A proxy is supposed to announce itself to the backend (a `Via` header), honour `Max-Forwards`
(a hop counter used by `TRACE`/`OPTIONS`), pass on interim `1xx` answers, and protect itself
against forwarding to itself. leannginx does none of these. The one with real consequences is the
loop: a `proxy_pass` that points back at the same server keeps forwarding to itself until it runs
out of connections, so a typo in the config can take the site down. It also talks HTTP/1.0 to the
backend, which is nginx's default too.

*RFC 9110 §7.6, §7.6.2, §7.6.3, §15.2; RFC 9112 §2.3*

## HTTPS: the certificate and the site can disagree

**Affects:** servers with several HTTPS sites. **Safe:** yes on a server with one site.

The certificate is chosen by the name the browser asks for during the TLS handshake, the site by
the `Host` header that comes after it. A client can ask for one name in the handshake and another
in `Host`; the standard says the server must then refuse (`421 Misdirected Request`). leannginx
serves the site named in `Host`. On hackme.click, with a single site, this changes nothing.

*RFC 9110 §7.4*

## Caching questions are only partly answered

**Affects:** bandwidth and caches. **Safe:** yes, content is always right.

Browsers ask "has this changed since…?" to avoid downloading a file again. leannginx answers the
common questions (`If-None-Match`, `If-Modified-Since` with today's date format) and proves those
answers right. It ignores `If-Match` and `If-Unmodified-Since`, which matter mostly for uploads
that overwrite files (leannginx has none). It only understands the modern date format, so a client
using one of the two old formats gets the full file instead of "not modified". Directory listings
and `return` texts never answer "not modified". A few edge cases are in the wrong order (a
matching ETag with an impossible byte range gets `304` instead of `416`), and a `304` for a
compressed file carries a slightly different ETag than the `200` would.

*RFC 9110 §5.6.7, §13.1.1, §13.1.2, §13.1.4, §13.2.1, §13.2.2, §15.4.5*

## Small things

**Affects:** edge cases. **Safe:** yes.

- A file whose timestamp is in the future is sent with that future `Last-Modified` date; the
  standard says to use the current time instead.
- `return 205;` sends a small HTML body; a 205 must have none.
- A `HEAD` request with a `Range` header gets `206`; ranges are only defined for `GET`.
- A request line over 32 KiB gets `431` instead of `414 URI Too Long`.
- A request target written as a full `https://…` URL is refused; `http://…` is accepted.

*RFC 9110 §8.8.2.1, §14.2, §15.3.6; RFC 9112 §3, §3.2.2*
