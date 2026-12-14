#!/usr/bin/env python3
"""Generate SRC/DOC/directive-coverage.md: every directive in nginx's official directive index
(https://nginx.org/en/docs/dirindex.html), classified against leannginx.

Usage: scripts/gen_coverage.py [dirindex.html]   (downloads the index if no file is given)

The directive lists (implemented, no-effect, refused) are read from SRC/LEAN/CODE/LeanNginx/Config.lean and
SRC/LEAN/PROOFS/LeanNginx/SpecConfig.lean, so the table follows the code. The *evidence* column (which
requirement or theorem states the directive's behaviour) is curated by hand in EVIDENCE below
and has to be kept in step with SRC/LEAN/PROOFS/LeanNginx/Requirements.lean.
"""
import collections, html, pathlib, re, sys, urllib.request

ROOT = pathlib.Path(__file__).resolve().parent.parent
INDEX_URL = "https://nginx.org/en/docs/dirindex.html"

# --- what the code accepts -------------------------------------------------------------------
config = (ROOT / "SRC/LEAN/CODE/LeanNginx/Config.lean").read_text()
specconfig = (ROOT / "SRC/LEAN/PROOFS/LeanNginx/SpecConfig.lean").read_text()

def blist(src, name):
    m = re.search(rf"def {name}\b[^=]*:=\s*\[(.*?)\]\s*\n\s*\n", src, re.S)
    if not m:
        m = re.search(rf"def {name}\b[^=]*:=\s*\[(.*?)\n\n", src, re.S)
    return re.findall(r'b!"([a-z0-9_]+)"', m.group(1))

known = re.findall(r'\| \.[a-zA-Z]+ => b!"([a-z0-9_]+)"', config.split("def Known.name")[1].split("def Known.all")[0])
silent = blist(config, "silentDirectives")
ignored = blist(config, "ignoredDirectives")
rejected = re.findall(r'\(b!"([a-z0-9_]+)",', config.split("def securityRejected")[1].split("inductive Ctx")[0])
security_names = blist(specconfig, "securityNames")
assert len(known) == 41, known

# --- evidence for implemented directives (hand-curated; keep in step with Requirements.lean) --
P, PP, SH, NE = "proved", "partly proved", "implemented, not proved", "accepted, no effect"
EVIDENCE = {
    "root": (P, "R7, R8, R9, R29"),
    "alias": (P, "R7, R10, R29"),
    "location": (P, "R4, R5, R6, R27 (no nested locations; regex captures unsupported)"),
    "index": (P, "R13, R29"),
    "autoindex": (P, "R11, R23"),
    "try_files": (P, "R12, R13, R29"),
    "error_page": (P, "R13, R28, R29, R32"),
    "auth_basic": (P, "R14, R15, R27, R29"),
    "auth_basic_user_file": (P, "R16"),
    "allow": (P, "R39 (first match wins; IPv4/IPv6 CIDR, `unix:`, `all`; client = TCP peer, no real_ip)"),
    "deny": (P, "R39 (403 before auth_basic, also across internal redirects)"),
    "proxy_pass": (P, "R17, R31, R35 (connect/read timeouts in the unverified shell)"),
    "proxy_set_header": (P, "R36, R31; inherited whole as nginx (`Settings.merge`); an empty value removes the field"),
    "return": (P, "R19, R33"),
    "server_name": (P, "R24, R25 (no regex or trailing-wildcard names: refused)"),
    "server": (P, "R24, R27"),
    "http": (P, "R27 (exactly one http block)"),
    "events": (SH, "block parsed; only `worker_connections` inside it has an effect"),
    "add_header": (P, "R18, R28; `effective_addHeaders_whole` (inherited whole, as nginx)"),
    "gzip": (P, "R22"),
    "listen": (PP, "R24 (port and address: a connection reaches only the servers of its local address; a host name is refused)"),
    "gzip_types": (PP, "`effective_nearest` (inheritance); effect on the choice not stated"),
    "gzip_min_length": (PP, "`effective_nearest`; effect not stated"),
    "gzip_comp_level": (PP, "`effective_nearest`; R22 round trip holds for every level"),
    "gzip_vary": (PP, "`effective_nearest`, `filePlan_gzip` (headers come from `gzipHeaders`)"),
    "default_type": (PP, "`effective_nearest`; MIME choice not stated"),
    "types": (PP, "`vector_types_last_wins` (test vector only)"),
    "ssl_certificate": (PP, "`effective_nearest`; TLS itself is LeanTLS, no handshake proof"),
    "ssl_certificate_key": (PP, "`effective_nearest`; TLS itself is LeanTLS, no handshake proof"),
    "access_log": (PP, "R32 (log lines escaped); writing the file is in the shell"),
    "server_tokens": (SH, "used for the `Server` header and error pages; no theorem"),
    "client_max_body_size": (SH, "enforced by the shell, `http` level only (refused elsewhere)"),
    "keepalive_timeout": (SH, "shell timer"),
    "error_log": (SH, "shell"),
    "worker_processes": (SH, "shell + SRC/NATIVE/reuseport.c (SO_REUSEPORT workers)"),
    "worker_connections": (SH, "shell, enforced per worker"),
    "use": (NE, "parsed, no effect (libuv picks the event method)"),
    "multi_accept": (NE, "parsed, no effect"),
    "accept_mutex": (NE, "parsed, no effect"),
    "accept_mutex_delay": (NE, "parsed, no effect"),
    "worker_aio_requests": (NE, "parsed, no effect"),
    "include": (SH, "expanded by the shell before elaboration (Main.lean)"),
}
assert set(EVIDENCE) - {"include"} == set(known), set(known) ^ set(EVIDENCE)

CORE = "ngx_core_module"
HTTP_CORE = "ngx_http_core_module"
MODULE_OF = {n: HTTP_CORE for n in EVIDENCE}
MODULE_OF.update({
    "index": "ngx_http_index_module", "autoindex": "ngx_http_autoindex_module",
    "auth_basic": "ngx_http_auth_basic_module", "auth_basic_user_file": "ngx_http_auth_basic_module",
    "proxy_pass": "ngx_http_proxy_module", "proxy_set_header": "ngx_http_proxy_module",
    "return": "ngx_http_rewrite_module",
    "add_header": "ngx_http_headers_module", "access_log": "ngx_http_log_module",
    "allow": "ngx_http_access_module", "deny": "ngx_http_access_module",
    "ssl_certificate": "ngx_http_ssl_module", "ssl_certificate_key": "ngx_http_ssl_module",
})
MODULE_OF.update({n: "ngx_http_gzip_module" for n in EVIDENCE if n.startswith("gzip")})
MODULE_OF.update({n: CORE for n in ["error_log", "include", "worker_processes", "worker_connections",
    "use", "multi_accept", "accept_mutex", "accept_mutex_delay", "worker_aio_requests", "events"]})
# Modules whose directives only live inside a block leannginx refuses (`upstream`), so a name
# shared with an accepted directive there is still not implemented.
BLOCK_ONLY = {"ngx_http_upstream_module"}

# --- the official index ----------------------------------------------------------------------
src = pathlib.Path(sys.argv[1]).read_text() if len(sys.argv) > 1 else \
    urllib.request.urlopen(INDEX_URL).read().decode()
entries = []  # (directive, module)
for href, name in re.findall(r'<a href="([^"#]+)#([a-z_0-9]+)">\2</a>', src):
    mod = href.rsplit("/", 1)[-1].removesuffix(".html")
    entries.append((name, mod))
entries = sorted(set(entries))

def http_side(mod):
    return mod == "ngx_core_module" or mod.startswith("ngx_http_")

def classify(name, mod):
    if not http_side(mod):
        return ("out of scope", "stream/mail/other module; refused by `nginx -t` (R28)")
    if name in EVIDENCE and MODULE_OF[name] == mod:
        return EVIDENCE[name]
    if name in EVIDENCE or mod in BLOCK_ONLY:
        if name in rejected or name in security_names:
            return ("refused (security)", "R28")
        return ("not implemented", "refused by `nginx -t` (R28)")
    if name in rejected:
        return ("refused (security)", "R28: refused with an explanation; silent acceptance would disable a protection")
    if name in security_names:
        return ("refused (security)", "R28: access-control/header directive, refused in every block")
    if name in silent:
        return (NE, "tuning knob, accepted silently (R28 lists it as no-effect)")
    if name in ignored:
        return (NE, "accepted with a warning (R28 lists it as no-effect)")
    return ("not implemented", "refused by `nginx -t` as unknown (R28)")

rows = [(n, m, *classify(n, m)) for n, m in entries]
ORDER = [P, PP, SH, NE, "refused (security)", "not implemented", "out of scope"]

def count(rs):
    c = collections.Counter(r[2] for r in rs)
    return [c.get(k, 0) for k in ORDER]

http_rows = [r for r in rows if http_side(r[1])]
oss_http = http_rows
other_rows = [r for r in rows if not http_side(r[1])]
by_mod = collections.defaultdict(list)
for r in http_rows:
    by_mod[r[1]].append(r)

out = []
w = out.append
w("<!-- Generated by scripts/gen_coverage.py from nginx's directive index; do not edit by hand. -->")
w("# Coverage of nginx directives\n")
w(f"Source: the official directive index, <{INDEX_URL}>: {len(entries)} (directive, module) entries,")
w(f"{len({n for n, _ in entries})} distinct directive names. leannginx serves HTTP only, so directives of the")
w("`stream`, `mail` and other non-HTTP modules are counted as out of scope.\n")
w("What the statuses mean:\n")
w("- **proved**: what the directive does is stated by a requirement in")
w("  [`Requirements.lean`](../LEAN/PROOFS/LeanNginx/Requirements.lean) (R1–R33) or a named spec theorem, proved for")
w("  every configuration, request and file-system state. It does not mean every nginx option of the")
w("  directive is supported; limits are noted in the evidence column.")
w("- **partly proved**: parsing and inheritance are proved (`effective_nearest`), or only part of the")
w("  effect is stated.")
w("- **implemented, not proved**: done by the unverified IO shell (`Main.lean`, `SRC/NATIVE/reuseport.c`).")
w("- **accepted, no effect**: tuning knobs that `nginx -t` accepts and the server ignores (listed in")
w("  `silentDirectives`/`ignoredDirectives`; R28 proves nothing else is ignored).")
w("- **refused (security)**: `nginx -t` refuses them because accepting them silently would switch off a")
w("  protection the operator asked for (R28).")
w("- **not implemented**: `nginx -t` refuses them as unknown. R28 (closed world) proves that every")
w("  directive not implemented or on a no-effect list is refused, so no directive is silently dropped.\n")

w("## Summary\n")
w("| Scope | entries | " + " | ".join(ORDER[:-1]) + " |")
w("|---|---:|" + "---:|" * (len(ORDER) - 1))
w(f"| HTTP and core modules | {len(http_rows)} | " + " | ".join(str(x) for x in count(http_rows)[:-1]) + " |")
w(f"\nOut of scope: {len(other_rows)} more entries in `stream`, `mail` and other non-HTTP modules (all refused).\n")
c = count(oss_http)
w(f"Of the {len(oss_http)} HTTP and core directive entries (open-source and commercial modules alike), {c[0]} are proved")
w(f"({100*c[0]/len(oss_http):.1f}%), {c[0]+c[1]} proved or partly proved ({100*(c[0]+c[1])/len(oss_http):.1f}%), and")
w(f"{c[0]+c[1]+c[2]} implemented in some form ({100*(c[0]+c[1]+c[2])/len(oss_http):.1f}%). Counting by directive is a coarse")
w("measure: `location` or `proxy_pass` is worth far more than `gzip_vary`.\n")

w("## By module (HTTP and core)\n")
w("| Module | entries | proved | partly | shell | no effect | refused (security) | not implemented |")
w("|---|---:|---:|---:|---:|---:|---:|---:|")
for mod in sorted(by_mod, key=lambda m: (-sum(count(by_mod[m])[:4]), m)):
    rs = by_mod[mod]
    k = count(rs)
    tag = ""
    w(f"| [{mod}](https://nginx.org/en/docs/{'' if mod.startswith('ngx_core') or not mod.startswith('ngx_http') else 'http/'}{mod}.html){tag} | {len(rs)} | " +
      " | ".join(str(x) for x in k[:6]) + " |")
w("")

w("## Directives leannginx accepts\n")
w("| Directive | Module | Status | Evidence |")
w("|---|---|---|---|")
for n, m, s, e in sorted(http_rows, key=lambda r: (ORDER.index(r[2]), r[0])):
    if s in (P, PP, SH, NE):
        w(f"| `{n}` | {m} | {s} | {e} |")
w("")
w("## Refused for security\n")
w(", ".join(f"`{n}`" for n in sorted({r[0] for r in http_rows if r[2] == 'refused (security)'})) + "\n")
w("## Not implemented (HTTP and core modules)\n")
for mod in sorted(by_mod):
    names = [r[0] for r in by_mod[mod] if r[2] == "not implemented"]
    if names:
        w(f"- **{mod}**: " + ", ".join(f"`{n}`" for n in names))
w("")
(ROOT / "SRC/DOC/directive-coverage.md").write_text("\n".join(out))
print("wrote SRC/DOC/directive-coverage.md;", dict(zip(ORDER, count(oss_http))), "of", len(oss_http))
