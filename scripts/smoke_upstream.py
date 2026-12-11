#!/usr/bin/env python3
"""Upstream for scripts/smoke.sh: serves a directory like `python3 -m http.server`, plus a few
paths that answer with awkward but possible upstream responses (chunked bodies, a reset after the
head, interim 1xx responses, a 101, conflicting Content-Length), and /echo-headers, which answers
with the request's method and header fields, one "name: value" line each (names lower-cased).
Usage: smoke_upstream.py PORT DIRECTORY"""
import http.server, socketserver, sys, functools, socket, struct

RAW = {
    "/chunked": b"HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\nContent-Type: text/plain\r\n\r\n"
                b"6\r\nhello \r\n8;ext=1\r\nchunked\n\r\n0\r\nX-Trailer: t\r\n\r\n",
    "/interim": b"HTTP/1.1 103 Early Hints\r\nLink: </x>\r\n\r\n"
                b"HTTP/1.1 200 OK\r\nContent-Length: 3\r\n\r\nok\n",
    "/dupcl": b"HTTP/1.1 200 OK\r\nContent-Length: 3\r\nContent-Length: 4\r\n\r\nabcd",
    "/extra": b"HTTP/1.1 200 OK\r\nContent-Length: 3\r\n\r\nabcEXTRA",
    "/switch": b"HTTP/1.1 101 Switching Protocols\r\nUpgrade: x\r\nConnection: upgrade\r\n\r\n",
    # a body shorter than its Content-Length, then the close
    "/short": b"HTTP/1.1 200 OK\r\nContent-Length: 10\r\n\r\nabc",
    # a malformed chunked body (bare LF after the second size): relayed up to the error, then closed
    "/badchunk": b"HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n5\r\nhello\r\n3\nabc\r\n0\r\n\r\n",
    # a chunked body followed by a second response: nothing after the last chunk is relayed
    "/chunktail": b"HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n5\r\nhello\r\n0\r\n\r\n"
                  b"HTTP/1.1 200 OK\r\nContent-Length: 4\r\n\r\nevil",
    # RFC 9112 §6.1: Transfer-Encoding in an HTTP/1.0 response is faulty framing (502)
    "/chunked10": b"HTTP/1.0 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n5\r\nhello\r\n0\r\n\r\n",
}

class H(http.server.SimpleHTTPRequestHandler):
    def log_message(self, *a):
        pass

    def echo_headers(self):
        body = ("method: " + self.command + "\n" +
                "".join(f"{k.lower()}: {v}\n" for k, v in self.headers.items())).encode()
        self.send_response(200)
        self.send_header("Content-Type", "text/plain")
        self.send_header("Content-Length", str(len(body)))
        self.end_headers()
        self.wfile.write(body)

    def do_OPTIONS(self):
        self.echo_headers()

    def do_GET(self):
        p = self.path.split("?")[0]
        if p.endswith("/echo-headers"):
            self.echo_headers()
        elif p in RAW:
            self.wfile.write(RAW[p]); self.wfile.flush(); self.close_connection = True
        elif p == "/reset":
            # a head promising 100000 bytes, a few of them, then a reset (RST, not FIN)
            self.wfile.write(b"HTTP/1.1 200 OK\r\nContent-Length: 100000\r\n\r\npartial")
            self.wfile.flush()
            self.connection.setsockopt(socket.SOL_SOCKET, socket.SO_LINGER, struct.pack("ii", 1, 0))
            self.connection.close()
            self.close_connection = True
        else:
            super().do_GET()

    def do_POST(self):
        # /echo: what framing the proxy sent (Content-Length, Transfer-Encoding) and the body
        cl = self.headers.get("Content-Length")
        te = self.headers.get("Transfer-Encoding")
        body = self.rfile.read(int(cl)) if cl else b""
        out = b"cl=%s te=%s body=%s" % ((cl or "-").encode(), (te or "-").encode(), body)
        self.send_response(200)
        self.send_header("Content-Length", str(len(out)))
        self.end_headers()
        self.wfile.write(out)

class S(socketserver.ThreadingMixIn, http.server.HTTPServer):
    daemon_threads = True
    allow_reuse_address = True

S(("127.0.0.1", int(sys.argv[1])), functools.partial(H, directory=sys.argv[2])).serve_forever()
