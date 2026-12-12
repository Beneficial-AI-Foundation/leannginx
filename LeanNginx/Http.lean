import LeanNginx.Uri
/-!
# HTTP/1.x request heads (RFC 9112)

`parseRequest` turns the bytes before the blank line into a `Request` or an HTTP status code
to answer with (400, 414, 501, 505). It is deliberately strict where laxness causes
request smuggling or header injection:

* field names must be tokens (so `Name :` and obs-folded lines are rejected),
* field values contain no NUL, CR, LF or other controls except HTAB,
* a body is framed by `Content-Length` (every value must agree) or, on HTTP/1.1, by
  `Transfer-Encoding: chunked` alone (`bodyFraming`): `Transfer-Encoding` on HTTP/1.0 is 400,
  together with `Content-Length` 400, chunked not the final coding (or applied twice) 400, another
  coding before chunked 501 (not implemented). The chunked body itself is decoded by
  `LeanNginx/Chunked.lean`,
* HTTP/1.1 needs a `Host` field; it is taken from the absolute-form target (`http://` or
  `https://`) or the `Host` header.

The first three are stated for all inputs in `Spec.lean`; the Host rules are pinned by vectors
(`vector_host_required`, `vector_bad_host`), and `hostName` strips a port and repairs a bracket
rather than fully validating the `uri-host` grammar.
-/
namespace LeanNginx

/-- RFC 9110 field-value bytes: VCHAR, obs-text, SP, HTAB (no NUL/CR/LF/DEL/controls). -/
def fieldByteOk (c : UInt8) : Bool := c == 9 || (32 ≤ c && c != 127)
def validValue (v : Bytes) : Bool := v.all fieldByteOk

def stripCR (l : Bytes) : Bytes := if l.getLast? == some 13 then l.dropLast else l

/-- Lines of a head; LF or CRLF terminated. -/
def headLines (head : Bytes) : List Bytes := (splitOnByte 10 head).map stripCR

/-- `name: value` with the name lower-cased and the value trimmed. -/
def parseField (l : Bytes) : Option (Bytes × Bytes) :=
  match splitFirst 58 l with
  | (_, none) => none
  | (n, some v) =>
    let v := trimWS v
    if isToken n && validValue v then some (lowerB n, v) else none

def parseFields : List Bytes → Option (List (Bytes × Bytes))
  | [] => some []
  | l :: ls => do
    let f ← parseField l
    let fs ← parseFields ls
    pure (f :: fs)

def headerVals (hs : List (Bytes × Bytes)) (name : Bytes) : List Bytes :=
  hs.filterMap fun (n, v) => if n == name then some v else none

def header? (hs : List (Bytes × Bytes)) (name : Bytes) : Option Bytes :=
  (headerVals hs name).head?

/-- Request fields that may occur at most once. nginx answers 400 ("client sent duplicate header
line") for a second `Host`, `Authorization`, `If-Modified-Since`, `If-Unmodified-Since`,
`If-Match`, `If-None-Match`, `If-Range` or `Expect` (`ngx_http_process_unique_header_line`).
Two `Authorization` or `If-None-Match` fields would otherwise let the server and a front proxy
read different values. -/
def singletonFields : List Bytes :=
  [b!"host", b!"authorization", b!"if-modified-since", b!"if-unmodified-since", b!"if-match",
   b!"if-none-match", b!"if-range", b!"expect"]

/-- No field of `singletonFields` occurs twice. -/
def singletonsOk (hs : List (Bytes × Bytes)) : Bool :=
  singletonFields.all fun n => (headerVals hs n).length ≤ 1

/-- Host characters we accept (letters, digits, `-`, `.`, `_`, and `:`/`[`/`]` for IPv6). -/
def hostByteOk (c : UInt8) : Bool := isAlpha c || isDigit c || b!"-._:[]".contains c

/-- Does `..` occur in `b`? -/
def hasDotDot : Bytes → Bool
  | 46 :: 46 :: _ => true
  | _ :: rest => hasDotDot rest
  | [] => false

/-- A reg-name byte (RFC 3986 §3.2.2, the DNS subset nginx accepts): letter, digit, `-`, `.`, `_`. -/
def regNameByte (c : UInt8) : Bool := isAlpha c || isDigit c || c == 45 || c == 46 || c == 95

/-- A byte inside an IPv6 literal's brackets: hex digit, `:` or `.` (embedded IPv4). -/
def v6Byte (c : UInt8) : Bool :=
  isDigit c || (97 ≤ c && c ≤ 102) || (65 ≤ c && c ≤ 70) || c == 58 || c == 46

/-- A port: one to five decimal digits (RFC 3986 §3.2.3). -/
def portOk (p : Bytes) : Bool := !p.isEmpty && p.length ≤ 5 && p.all isDigit

/-- The shape of a `Host` value (RFC 9110 §7.2, RFC 3986 §3.2): `[v6]` or a reg-name, optionally
followed by `:port`. A `:`, `[` or `]` anywhere else, a non-numeric port, or brackets that do not
wrap an IPv6 literal make the request 400 instead of being rewritten (issue #8). -/
def hostShape (h : Bytes) : Bool :=
  match h with
  | 91 :: rest =>
    match splitFirst 93 rest with
    | (v6, some after) =>
      !v6.isEmpty && v6.all v6Byte &&
        (match after with
         | [] => true
         | 58 :: p => portOk p
         | _ => false)
    | (_, none) => false
  | _ =>
    match splitFirst 58 h with
    | (name, none) => !name.isEmpty && name.all regNameByte
    | (name, some p) => !name.isEmpty && name.all regNameByte && portOk p

def hostOk (h : Bytes) : Bool :=
  !h.isEmpty && h.all hostByteOk && !hasDotDot h && h.head? != some 46 && hostShape h

/-- Drop a `:port` suffix (not for bracketed IPv6 literals' inner colons) and one trailing dot. -/
def hostName (h : Bytes) : Bytes :=
  let h := lowerB h
  let noPort :=
    if h.head? == some 91 then (splitFirst 93 h).1 ++ [93]  -- "[v6]:port" → "[v6]"
    else (splitFirst 58 h).1
  if noPort.getLast? == some 46 then noPort.dropLast else noPort

structure Request where
  method : Bytes
  /-- The request target as sent, absolute form included (`Request.originTarget` is nginx's
  `$request_uri`). -/
  target : Bytes
  /-- Path part of the target (still percent-encoded). -/
  path : Bytes
  query : Option Bytes
  /-- HTTP/1.`minor` (0 or 1). -/
  minor : Nat
  /-- Header fields, names lower-cased, in arrival order. -/
  headers : List (Bytes × Bytes)
  /-- Validated, lower-cased host without port (from the target or the `Host` header). -/
  host : Option Bytes
  contentLength : Nat
  /-- The body is framed by `Transfer-Encoding: chunked` (then `contentLength` is 0 and there is
  no `Content-Length` field). -/
  chunked : Bool := false
  deriving Repr, Inhabited, DecidableEq

/-- `HTTP/1.0` → 0, `HTTP/1.1` → 1; `HTTP/1.2` … `HTTP/1.9` are handled as 1.1 (RFC 9110 §2.5: a
server SHOULD treat a higher minor version of a major version it implements as the highest minor
it supports; nginx accepts them too); other versions are 505, garbage is 400. -/
def parseVersion : Bytes → Except Nat Nat
  | [72, 84, 84, 80, 47, a, 46, b] =>
    if a == 49 && b == 48 then .ok 0
    else if a == 49 && isDigit b then .ok 1
    else if isDigit a && isDigit b then .error 505
    else .error 400
  | _ => .error 400

def maxTarget : Nat := 8192

/-- What follows the scheme of an absolute-form target: `http://` or `https://`, in any letter
case (RFC 9112 §3.2.2: a server MUST accept the absolute-form; schemes are case-insensitive). -/
def absoluteRest (t : Bytes) : Option Bytes :=
  if isPrefixB b!"http://" (lowerB t) then some (t.drop 7)
  else if isPrefixB b!"https://" (lowerB t) then some (t.drop 8)
  else none

/-- The authority of an absolute-form target (after `scheme://`) and what follows it (RFC 3986
§3.2: the authority ends at the first `/`, `?` or `#`; `#` is not a target byte). The second part
is the rest after the authority's `/` (`none` when nothing follows); a query right after the
authority (`http://h?q`) is kept, so the path is then `/` (RFC 9112 §3.2.2, RFC 3986 §6.2.3). -/
def splitAuthority (rest : Bytes) : Bytes × Option Bytes :=
  let a := rest.takeWhile (fun c => c != 47 && c != 63)
  match rest.drop a.length with
  | 47 :: x => (a, some x)
  | [] => (a, none)
  | x => (a, some x)

/-- The target without a fragment: everything before the first `#` (RFC 3986 §3.5: the fragment
is not part of what a request asks for; a client should not send it, and nginx drops it). -/
def dropFragment (t : Bytes) : Bytes := t.takeWhile (· != 35)

/-- Origin-form `/p?q`, or absolute-form `http://host/p?q` or `https://host/p?q` (its host
overrides `Host`). Whether an `https` target may be answered on this connection is decided later
(`misdirected`). The request line's fragment, if any, is dropped before (`dropFragment`). -/
def parseTarget (t : Bytes) : Except Nat (Option Bytes × Bytes × Option Bytes) :=
  if t.length > maxTarget then .error 414
  else if !t.all targetByteOk then .error 400
  else match t with
    | 47 :: _ => let (p, q) := splitTarget t; .ok (none, p, q)
    | _ =>
      match absoluteRest t with
      | some rest =>
        let (auth, path?) := splitAuthority rest
        let (p, q) := splitTarget (47 :: path?.getD [])
        if hostOk auth then .ok (some (hostName auth), p, q) else .error 400
      | none => .error 400

def parseContentLength (hs : List (Bytes × Bytes)) : Except Nat Nat :=
  match headerVals hs b!"content-length" with
  | [] => .ok 0
  | v :: vs =>
    match parseNat? v with
    | none => .error 400
    | some n => if vs.all (· == v) then .ok n else .error 400

/-- The transfer codings a request lists, in order: every `Transfer-Encoding` field split at
commas, each element trimmed and lower-cased, empty elements dropped (RFC 9110 §5.6.1). -/
def teCodings (hs : List (Bytes × Bytes)) : List Bytes :=
  (((headerVals hs b!"transfer-encoding").flatMap (splitOnByte 44)).map
    (fun t => lowerB (trimWS t))).filter (fun t => !t.isEmpty)

/-- How the body of a request is framed: `.ok false` by `Content-Length` (or empty), `.ok true` by
`Transfer-Encoding: chunked`. RFC 9112 §6.1/§6.3 and nginx: `Transfer-Encoding` in an HTTP/1.0
request is 400; with `Content-Length` too it is 400; chunked must be the final coding and applied
once, else the length cannot be determined (400); a coding before chunked is one this server does
not implement (501). Every refusal closes the connection (`closesStream`). -/
def bodyFraming (minor : Nat) (hs : List (Bytes × Bytes)) : Except Nat Bool :=
  if (headerVals hs b!"transfer-encoding").isEmpty then .ok false
  else if minor == 0 then .error 400
  else if !(headerVals hs b!"content-length").isEmpty then .error 400
  else
    let cs := teCodings hs
    if cs == [b!"chunked"] then .ok true
    else if cs.getLast? == some b!"chunked" && !cs.dropLast.contains b!"chunked" then .error 501
    else .error 400

def parseHost (minor : Nat) (fromTarget : Option Bytes) (hs : List (Bytes × Bytes)) :
    Except Nat (Option Bytes) :=
  match headerVals hs b!"host" with
  | [] => if minor == 1 then .error 400 else .ok fromTarget  -- RFC 9112 §3.2: 1.1 MUST carry a Host field
  | [h] =>
    if !hostOk h then .error 400
    else .ok (fromTarget <|> some (hostName h))
  | _ => .error 400

/-- Host values we can carry around: non-empty, host characters only. -/
def hostOk' : Option Bytes → Bool
  | none => true
  | some h => !h.isEmpty && h.all hostByteOk

/-- Parse a request head (everything before the empty line). Errors are HTTP status codes.
Written as explicit matches (no `do`) so that the specs can follow every branch. -/
def parseRequest (head : Bytes) : Except Nat Request :=
  match headLines head with
  | [] => .error 400
  | line :: rest =>
    match splitOnByte 32 line with
    | [m, t, v] =>
      if !isToken m then .error 400 else
      match parseVersion v with
      | .error e => .error e
      | .ok minor =>
      match parseTarget (dropFragment t) with
      | .error e => .error e
      | .ok (thost, path, query) =>
      match parseFields rest with
      | none => .error 400
      | some fields =>
      match bodyFraming minor fields with
      | .error e => .error e
      | .ok chunked =>
      if !singletonsOk fields then .error 400 else
      match parseContentLength fields with
      | .error e => .error e
      | .ok cl =>
      match parseHost minor thost fields with
      | .error e => .error e
      | .ok host =>
      if hostOk' host then
        .ok { method := m, target := dropFragment t, path, query, minor, headers := fields, host,
              contentLength := cl, chunked }
      else .error 400
    | _ => .error 400

/-- The status the request line alone already decides, if any: not exactly `method SP target SP
version`, a method that is not a token, a version or target that does not parse. A line without a
version (HTTP/0.9's `GET /path`) is 400 (RFC 9112 §2.3: a server need not speak HTTP/0.9, and
leannginx does not). Whatever follows such a line, the head is refused with this status
(`requestLineError_parseRequest`), so the shell answers as soon as the line is complete instead of
waiting for the end of the head. -/
def requestLineError (line : Bytes) : Option Nat :=
  match splitOnByte 32 line with
  | [m, t, v] =>
    if !isToken m then some 400 else
    match parseVersion v with
    | .error e => some e
    | .ok _ =>
      match parseTarget (dropFragment t) with
      | .error e => some e
      | .ok _ => none
  | _ => some 400

/-- The methods of RFC 9110 §9.3 and PATCH (RFC 5789): the ones a server is expected to
recognise. A static location answers 405 to one of these other than GET and HEAD, and 501 to any
other method (§9.1, §15.6.2). Method names are case-sensitive: `get` is not `GET`. -/
def knownMethod (m : Bytes) : Bool :=
  [b!"GET", b!"HEAD", b!"POST", b!"PUT", b!"DELETE", b!"CONNECT", b!"OPTIONS", b!"TRACE",
   b!"PATCH"].contains m

/-- nginx's `$request_uri`: the path and query as received, in origin form. For an origin-form
target this is the target itself; for an absolute-form target (`GET http://host/x?y`) the
scheme and authority are dropped (`/x?y`), so `$request_uri` always starts with `/` and can never
name another host in a `Location` header. -/
def Request.originTarget (r : Request) : Bytes :=
  match r.query with
  | some q => r.path ++ 63 :: q
  | none => r.path

/-- Whether an interim `100 Continue` should be sent: only to an HTTP/1.1 client that asked for
it with `Expect: 100-continue`. RFC 9110 §10.1.1 / RFC 9112 §9.3: a server MUST NOT send 100 to an
HTTP/1.0 client. The IO shell additionally sends it only while the body is still pending. -/
def Request.wants100Continue (r : Request) : Bool :=
  r.minor == 1 && (header? r.headers b!"expect").map lowerB == some b!"100-continue"

/-- Should the connection stay open after this request? (RFC 9112 §9.3) -/
def Request.keepAlive (r : Request) : Bool :=
  let conn := (headerVals r.headers b!"connection").map lowerB
  let has (tok : Bytes) := conn.any fun v => (splitOnByte 44 v).any (trimWS · == tok)
  if r.minor == 1 then !has b!"close" else has b!"keep-alive"

/-- If a head ends at the line feed at `i` (followed by LF, or by CR LF), where the body starts. -/
def headEndAt (b : ByteArray) (i : Nat) : Option Nat :=
  if b.get! i == 10 then
    if i + 1 < b.size && b.get! (i + 1) == 10 then some (i + 2)
    else if i + 2 < b.size && b.get! (i + 1) == 13 && b.get! (i + 2) == 10 then some (i + 3)
    else none
  else none

/-- The first `i ≥ start` where a head ends. -/
def findHeadEndFrom (b : ByteArray) (i : Nat) : Option (Nat × Nat) :=
  if i < b.size then
    match headEndAt b i with
    | some e => some (i, e)
    | none => findHeadEndFrom b (i + 1)
  else none
termination_by b.size - i

/-- Where the head ends in a receive buffer: `(headLen, bodyStart)`, at the first empty line
(CRLFCRLF, LFLF or LFCRLF). Spec: `findHeadEnd_first`. -/
def findHeadEnd (b : ByteArray) : Option (Nat × Nat) := findHeadEndFrom b 0

end LeanNginx
