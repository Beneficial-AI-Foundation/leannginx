import LeanNginxSpec.Vocabulary
/-!
# Secondary specs: VirtualHosts

The requirements these primary specs are made of, each stated in full as a `def … : Prop`
with its requirement text (sentence, details, source). The statements are those of
`SRC/LEAN/PROOFS/LeanNginx/Requirements.lean`; the proof of each spec, under the same name in
`SRC/LEAN/PROOFS/LeanNginxProofs/SECONDARY_SPECS/VirtualHosts.lean`, is that theorem, so Lean checks
on every build that the two statements are the same.
-/

set_option linter.unusedVariables false

namespace LeanNginxSpec
open LeanNginx LeanNginx.Proofs
open LeanNginx.Spec (securityNames)
open LeanNginx.Spec (rfcFileAnswer rfcStep3 rfcStep4 rfcStep5)
open LeanNginx.Spec (nginxSelect)
open LeanNginx.Model (Sat World Snap mops clientLink mAccept mLink run Chan Ev Rx)
open LeanNginx.Spec (ConnTrace PlainOnTls Clean txData ProxyTrace ProxyOnTrace reqBytes)
open LeanNginx.Spec (Exchange continueEv rxData tlsPlan closeNotify)
open LeanNginx.Spec (argOf LocHeadText hackmeConf serverView ImfFixdate)
open LeanNginx.Spec (Unsupported)
open LeanNginx.Spec (FieldLineRfc TokenRfc FieldValueRfc TCharRfc FieldVCharRfc)
open LeanNginx.Spec (LimLog FreeLog pauseLog limTransRun)
open LeanNginx.Spec (WRec wireOf appData IsKU linkProg)

/--SECONDARY SPEC
**R24. The server block is chosen as nginx does, and only for hosts it names.** A connection
only reaches the servers of the address it was accepted on: the chosen server is a configured one,
restricted to its `listen`s on the connection's port, each of which names the connection's local
address or, when no server names that address on the port, every address; so a server that
listens on `127.0.0.1` alone is never chosen for a connection to another address, whatever `Host`
it sends. The chosen server is configured and listens on the request's port. If some server on that port names the
host exactly, the chosen one does. A server chosen by wildcard has a `*.dom`/`.dom` name that
matches the host (with the dot boundary: `*.example.com` does not match `evil-example.com`), and
the longest matching wildcard wins. The order is nginx's and the choice is determined, not only
valid: the first server that names the host exactly; else the first of the longest matching
wildcards; else (no server names the host) the `default_server` on the port, else the first server
on it. A request without a host goes to the first server with the empty name (`server_name ""`,
or no `server_name`, nginx's default), else to the same fallback. Trailing wildcards and regex names are refused by `nginx -t`.
Source: nginx documentation, `server_name`, "How nginx processes a request".
-/
def R24_server_choice : Prop :=
  ∀ (servers : List Server) (port : Nat),
    (∀ host s, selectServer servers port host = some s →
      s ∈ servers ∧ s.listens.any (·.port == port) = true) ∧
    (∀ h s, s ∈ serversOn servers port → h ∈ s.names →
      ∃ s', selectServer servers port (some h) = some s' ∧ h ∈ s'.names) ∧
    (∀ h s, bestWildcard h (serversOn servers port) = some s →
      s ∈ serversOn servers port ∧
        ∃ p ∈ s.names, (p.head? = some 42 ∨ p.head? = some 46) ∧ nameMatches p h = true) ∧
    (∀ h s, bestWildcard h (serversOn servers port) = some s →
      ∀ s' ∈ serversOn servers port, wildScore h s' ≤ wildScore h s) ∧
    (∀ dom host, nameMatches (b!"*." ++ dom) host = true → ∃ p, host = p ++ (46 :: dom)) ∧
    (∀ host, (∀ h, host = some h →
        (∀ s ∈ serversOn servers port, h ∉ s.names) ∧ bestWildcard h (serversOn servers port) = none) →
      (host = none → ∀ s ∈ serversOn servers port, s.hasEmptyName = false) →
      selectServer servers port host =
        ((serversOn servers port).find? (·.listens.any fun l => l.port == port && l.default) <|>
          (serversOn servers port).head?)) ∧
    (∀ (la : ClientAddr) host s, selectServer (localServers servers la port) port host = some s →
      ∃ s0 ∈ servers, s = { s0 with listens := s.listens } ∧ s.listens ≠ [] ∧
        ∀ l ∈ s.listens, l ∈ s0.listens ∧ l.port = port ∧
          ((la.unmapped ≠ .unknown ∧ listenAddr l = some la.unmapped) ∨
           (listenAddr l = none ∧ ∀ s' ∈ servers, ∀ l' ∈ s'.listens, l'.port = port →
              la.unmapped = .unknown ∨ listenAddr l' ≠ some la.unmapped))) ∧
    (∀ h, (∃ s ∈ serversOn servers port, h ∈ s.names) →
      selectServer servers port (some h) = (serversOn servers port).find? (·.names.contains h)) ∧
    (∀ h s pre post, (∀ x ∈ serversOn servers port, h ∉ x.names) →
      serversOn servers port = pre ++ s :: post → 0 < wildScore h s →
      (∀ x ∈ pre, wildScore h x < wildScore h s) → (∀ x ∈ post, wildScore h x ≤ wildScore h s) →
      selectServer servers port (some h) = some s) ∧
    selectServer servers port none =
      ((serversOn servers port).find? (·.hasEmptyName) <|>
        (serversOn servers port).find? (·.listens.any fun l => l.port == port && l.default) <|>
        (serversOn servers port).head?)

/--SECONDARY SPEC
**R38. The certificate's server answers, or the answer is 421; and four small rules.** On a
TLS connection, when the server whose certificate was sent (the one the SNI name selects, or the
port's default without SNI; the shell picks the certificate with the same `certServer`, or the
first certificate among the servers on the port when that server has none, always among the
servers of the connection's local address, R24) is not the server the request's host selects, the answer is 421 Misdirected Request, whatever the file system
says; an `https://` target on a connection without TLS is 421 too. Plain HTTP is otherwise
answered exactly as before (`serveRequest`, with the preconditions of R37). Every
`Last-Modified` a file answer carries is `lastModified mtime now`: the file's time, or the
response time if that is in the future, never later than `now` (the shell uses one clock reading
for `now` and `Date`). A 205 carries `Content-Length: 0` and no content. `Range` is only for GET
and HEAD (a HEAD gets the head a GET gets, R40c): any other method gets the whole file. A head over
`maxHead` is answered 414 exactly when its request line has no line feed within its first
`maxTarget + 1` bytes (the target is what is too long), else 431 (the shell answers `frame`'s
`tooLarge` with `tooLargeCode`). Absolute-form `https://` targets are accepted like `http://`
ones, their authority (up to the first `/` or `?`) being the host; an empty path is `/`.
`nginx -t` refuses a configuration in which two `listen`s on the same address and port disagree on
`ssl`: the shell opens one socket per address and port, so a plain server is never reached over
TLS with another server's certificate (the re-review's 200-instead-of-421), and every server on a
TLS socket has an `ssl` listen and so its own certificate (the shell refuses to start otherwise).
Not covered: the certificate's server and the host's are compared as servers, so two names of one
server never conflict, and a certificate is assumed to cover its server's names (the
configuration's job); a request without a host (HTTP/1.0 without `Host`) is never 421; an
`http://` target over TLS is served.
Source: RFC 9110 §7.4, §8.8.2.1, §14.2, §15.3.6, §15.5.20; RFC 9112 §3, §3.2.2.
-/
def R38_misdirected_and_small : Prop :=
    (∀ (h : HttpConf) (port : Nat) (sni : Option Bytes) (host : Bytes) (req : Request)
      (vars : Server → Vars) (users : Bytes → List (Bytes × Bytes)) (o : Bytes → Option Kind),
      req.host = some host →
      (certServer h.servers port sni).map (·.idx) ≠ (selectServer h.servers port (some host)).map (·.idx) →
      (answerRequest h port true sni req vars users).run o = errorFinal h 421 []) ∧
    (∀ (h : HttpConf) (port : Nat) (sni : Option Bytes) (host : Bytes) (req : Request)
      (vars : Server → Vars) (users : Bytes → List (Bytes × Bytes)) (o : Bytes → Option Kind),
      req.host = some host →
      (certServer h.servers port sni).map (·.idx) = (selectServer h.servers port (some host)).map (·.idx) →
      (answerRequest h port true sni req vars users).run o =
        condFinal h req ((serveRequest h port req vars users).run o)) ∧
    (∀ (h : HttpConf) (port : Nat) (sni : Option Bytes) (req : Request)
      (vars : Server → Vars) (users : Bytes → List (Bytes × Bytes)) (o : Bytes → Option Kind),
      isPrefixB b!"https://" (lowerB req.target) = true →
      (answerRequest h port false sni req vars users).run o = errorFinal h 421 []) ∧
    (∀ (h : HttpConf) (port : Nat) (sni : Option Bytes) (req : Request) (vars : Server → Vars)
      (users : Bytes → List (Bytes × Bytes)) (o : Bytes → Option Kind),
      isPrefixB b!"https://" (lowerB req.target) = false →
      (answerRequest h port false sni req vars users).run o =
        condFinal h req ((serveRequest h port req vars users).run o)) ∧
    (∀ (req : Request) (mime : Bytes) (size : Nat) (mtime now : Int) (tag v : Bytes),
      (b!"Last-Modified", v) ∈ (fileResponse req mime size mtime now tag).headers →
      v = httpDate (lastModified mtime now)) ∧
    (∀ mtime now : Int, lastModified mtime now ≤ now ∧ (mtime ≤ now → lastModified mtime now = mtime)) ∧
    (∀ head pre ct body post, simpleWire head 205 pre ct body post =
      renderHead 205 (pre ++ [(b!"Content-Length", b!"0")] ++ post)) ∧
    (∀ (req : Request) (size : Nat), req.method ≠ b!"GET" → req.method ≠ b!"HEAD" →
      rangeFor req size = .full) ∧
    (∀ buf : ByteArray, (tooLargeCode buf = 414 ∨ tooLargeCode buf = 431) ∧
      (tooLargeCode buf = 414 ↔ ∀ j, skipNL buf 0 ≤ j → j ≤ skipNL buf 0 + maxTarget →
        j < buf.size ∧ buf.get! j ≠ 10)) ∧
    (∀ r, absoluteRest (b!"http://" ++ r) = some r ∧ absoluteRest (b!"https://" ++ r) = some r) ∧
    (∀ t rest, t.length ≤ maxTarget → t.all targetByteOk = true → t.head? ≠ some 47 →
      absoluteRest t = some rest → hostOk (splitAuthority rest).1 = true →
      ∃ p q, parseTarget t = .ok (some (hostName (splitAuthority rest).1), p, q)) ∧
    (parseRequest b!"GET https://a.example/x?y HTTP/1.1\r\nHost: b.example").toOption.map
      (fun r => (r.host, r.path, r.originTarget)) = some (some b!"a.example", b!"/x", b!"/x?y") ∧
    (∀ (ds : List Directive) (cfg : Config) (w : List String), elabConfig ds = .ok (cfg, w) →
      ∀ s ∈ cfg.http.servers, ∀ s' ∈ cfg.http.servers, ∀ l ∈ s.listens, ∀ l' ∈ s'.listens,
        l.addr = l'.addr → l.port = l'.port → l.ssl = l'.ssl)

end LeanNginxSpec
