# Proposed text from fix/vhost (for the integrator)

This file is not meant to stay. It proposes the text that README.md, pages/leannginx.md,
docs/function-audit.md and CLAUDE.md need after the fix/vhost branch. Those files belong to the
integrator, so this branch leaves them unchanged.

## README.md, requirements table

Replace these rows:

| R24–R26 | A connection reaches only the servers of the address it was accepted on (`listen 127.0.0.1:…` is not reachable from another address, whatever the `Host`); among them the server block is chosen in nginx's order and the choice is determined (first exact name, then the first of the longest wildcards, then `default_server`, then the first server); `$server_name` from the configuration and `$request_uri` always origin-form; small RFC MUSTs |
| R33 | Every `Location` the server builds keeps only URL bytes. It is one of three shapes: a path with exactly one leading `/` (so `GET //evil.com/` with `return 302 $request_uri` answers `/evil.com/`), an absolute URL whose host the configured text wrote, or a relative path. Every `Location` of an in-memory answer has one of those shapes or is the operator's own `error_page` URL or `add_header` entry. `nginx -t` refuses `$server_name` in a redirect of a nameless server |

## README.md, "Fixed after review" list

Add:

- `GET //evil.com/` with `return 302 $request_uri;` sent `Location: //evil.com/`, which is
  scheme-relative and leaves the site. `https://$server_name$request_uri` in a server without a
  name gave `https:////evil.com/x`. The `Location` is now built by `redirectLocation`. That
  function drops control bytes, collapses leading `/` and `\` into one `/`, and keeps a scheme
  only when the configured text starts with one. `nginx -t` refuses `$server_name` in a
  redirect of a server that has no name. R33 proves the result for every request and
  configuration, end to end through `answerRequest`.
- `listen` addresses were parsed but ignored, so `listen 127.0.0.1:8080; server_name
  admin.internal;` answered any client that sent `Host: admin.internal`. Each connection now
  sees only the servers of its local address (`Config.atLocal`, nginx's per-address server
  lists), and TLS certificate selection follows the same rule. `nginx -t` refuses a `listen`
  with a host name: only IP addresses, `*` and `localhost` are accepted. R24 proves the result.

## README.md, directive table (`server` row)

`listen` (`port`, `addr:port` with an IPv4/IPv6 address, `*` or `localhost`, `[v6]:port`,
`default_server`, `ssl`; the address restricts which connections reach the server)

## pages/leannginx.md

Use the same wording as the two README rows above for R24 and R33.

## docs/function-audit.md

| Function | Status | Specs |
|---|---|---|
| `localServers`, `Server.keepListens`, `Listen.onAddr`, `Listen.onAny`, `listenAddr`, `ClientAddr.unmapped`, `HttpConf.atLocal`, `Config.atLocal` | HAS | `selectServer_local`, `localServers_mem`, `onAddr_iff`, `onAny_iff`, `atLocal_servers`, `vector_listen_address` (R24) |
| `selectServer`, `bestWildcard` (add) | HAS | `selectServer_exact_first`, `selectServer_wildcard_first`, `bestWildcard_first`, `vector_server_wildcard_step` (R24) |
| `redirectLocation`, `redirectTarget`, `splitScheme`, `hasAuthority`, `literalScheme`, `locByteOk`, `isSlashB`, `authEndB`, `schemeByte` | HAS | `redirectLocation_shape`, `redirectTarget_shape`, `redirectTarget_literal_host`, `vector_open_redirect` (R33) |
| `dirRedirect` | HAS | `dirRedirect_plain` (R33) |
| `serverNameRedirect`, `checkRedirectHost` | HAS | `elabServer_redirect_host`, `elabConfig_redirect_host` (R33) |
| `parseListen` (change) | HAS | `vector_listen_parse` (a host name is refused) (R28) |
| `parseVersion` | HAS | `parseVersion_ok` (R41) |
| `cleanName` | HAS | `cleanName_tchar` (R18) |
| `answerRequest` (add) | HAS | `answerRequest_locations` (R33) |
| `pickIdentity` | OK-IO | sees `Config.atLocal` (the servers of the connection's address), certificate choice through `certServer` (R24, R38) |

## CLAUDE.md

- Add `SpecVhost.lean` (local address, nginx's server order, `Location`, `parseVersion`) to the
  list of spec files.
- Change the theorem count to 642 (audit run on 2026-12-11).
- Change the smoke check count to 206. On Ubuntu with OpenSSL 3.0.13, "https TLS 1.3" fails:
  `s_client` prints no `Protocol :` line for TLS 1.3 there. That is the environment, not the
  server.
- New rule: every `Location` goes through `redirectLocation` (`redirectTarget`, `dirRedirect`).
  A new redirect source must go through it too, or `answerRequest_locations` breaks.
- New rule: `Main.serveConn` restricts the configuration to the connection's local address
  (`Config.atLocal`) before anything else. Selection by `Host` or SNI never sees servers of
  other addresses.
