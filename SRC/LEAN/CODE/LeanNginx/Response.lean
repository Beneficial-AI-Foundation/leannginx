import LeanNginx.Route
/-!
# Responses (pure)

Status lines and headers (`renderHead`), nginx-style error pages, MIME types, HTTP dates
(written as IMF-fixdate, read in all three formats: `parseHttpDate`), `ETag`/`Last-Modified`,
preconditions in RFC 9110 §13.2.2 order (`preconditions`, `fileAnswer`), byte ranges (GET and HEAD),
and the autoindex listing.

Header injection is impossible by construction: `renderHead` drops every byte that is not a
legal field byte from names and values, so a CR or LF can never reach the wire inside a header
(specs `renderHead_values_safe`, `renderHead_names_safe`), and every field line it writes matches
RFC 9110's `field-line` grammar (`SpecGrammar.lean`, R70). Ranges are proved to stay inside the
file (`resolveRange_bounds`).
-/
namespace LeanNginx

def crlf : Bytes := [13, 10]

def reason (code : Nat) : Bytes :=
  match code with
  | 100 => b!"Continue" | 103 => b!"Early Hints" | 200 => b!"OK" | 201 => b!"Created" | 204 => b!"No Content"
  | 205 => b!"Reset Content"
  | 206 => b!"Partial Content" | 301 => b!"Moved Permanently" | 302 => b!"Moved Temporarily"
  | 303 => b!"See Other" | 304 => b!"Not Modified" | 307 => b!"Temporary Redirect"
  | 308 => b!"Permanent Redirect" | 400 => b!"Bad Request" | 401 => b!"Unauthorized"
  | 403 => b!"Forbidden" | 404 => b!"Not Found" | 405 => b!"Not Allowed"
  | 408 => b!"Request Time-out" | 409 => b!"Conflict" | 410 => b!"Gone" | 411 => b!"Length Required" | 412 => b!"Precondition Failed"
  | 413 => b!"Request Entity Too Large" | 414 => b!"Request-URI Too Large"
  | 416 => b!"Requested Range Not Satisfiable" | 421 => b!"Misdirected Request"
  | 429 => b!"Too Many Requests"
  | 431 => b!"Request Header Fields Too Large"
  | 500 => b!"Internal Server Error" | 501 => b!"Not Implemented" | 502 => b!"Bad Gateway"
  | 503 => b!"Service Temporarily Unavailable" | 504 => b!"Gateway Time-out"
  | 505 => b!"HTTP Version Not Supported" | 508 => b!"Loop Detected"
  | _ => []

def statusLine (code : Nat) : Bytes :=
  b!"HTTP/1.1 " ++ decDigits code ++ (32 :: reason code) ++ crlf

/-- A field name as written: its `tchar` bytes. A name with none (which `nginx -t` and the
parsers never let through: `add_header` and `proxy_set_header` names and upstream field names are
tokens) is written `X`, so that every line is a `field-line` (a token is not empty). -/
def cleanName (n : Bytes) : Bytes :=
  let m := n.filter isTChar
  if m.isEmpty then b!"X" else m

/-- A field value as written: its legal field bytes, without leading or trailing blanks (RFC 9110
§5.5: a `field-value` neither starts nor ends with whitespace). -/
def cleanValue (v : Bytes) : Bytes := trimWS (v.filter fieldByteOk)

def renderField (f : Bytes × Bytes) : Bytes := cleanName f.1 ++ b!": " ++ cleanValue f.2 ++ crlf

/-- Status line, header fields, empty line. -/
def renderHead (code : Nat) (hs : List (Bytes × Bytes)) : Bytes :=
  statusLine code ++ hs.flatMap renderField ++ crlf

/-- Status codes whose responses never carry content (RFC 9110 §6.4.1): 1xx, 204, 304. A body
after such a head would be read by the client as the start of the next response. -/
def bodyless (code : Nat) : Bool := code / 100 == 1 || code == 204 || code == 304

/-- The `Content-Type` field of an in-memory answer: none when the type is empty (an error status
without a built-in page, as nginx sends it: `return 418` is an empty 418 without a type). -/
def ctypeField (ctype : Bytes) : List (Bytes × Bytes) :=
  if ctype.isEmpty then [] else [(b!"Content-Type", ctype)]

/-- The bytes of a response whose body is in memory (`return`, error pages, directory listings).
`pre` and `post` are the headers around the content headers (`Server`/`Date`, and
`add_header`/`Connection`). A bodyless status gets no `Content-Type`, no `Content-Length` and no
body (RFC 9110 §8.6, §15.3.5); a 205 gets `Content-Length: 0` and no body, whatever text the
configuration gave it (§15.3.6: a server MUST NOT generate content in a 205); a HEAD request gets
the head a GET would get, without the body (§9.3.2). -/
def simpleWire (head : Bool) (code : Nat) (pre : List (Bytes × Bytes)) (ctype body : Bytes)
    (post : List (Bytes × Bytes)) : Bytes :=
  if bodyless code then renderHead code (pre ++ post)
  else if code == 205 then renderHead code (pre ++ [(b!"Content-Length", b!"0")] ++ post)
  else
    renderHead code (pre ++ ctypeField ctype ++ [(b!"Content-Length", decDigits body.length)] ++ post) ++
      (if head then [] else body)

/-! ## HTML -/

def htmlEscape : Bytes → Bytes
  | [] => []
  | c :: rest =>
    (if c == 38 then b!"&amp;" else if c == 60 then b!"&lt;" else if c == 62 then b!"&gt;"
     else if c == 34 then b!"&quot;" else [c]) ++ htmlEscape rest

def serverName (tokens : Bool) : Bytes := if tokens then b!"leannginx/0.1.0" else b!"leannginx"

/-- The words in the title of nginx's built-in page for `code`: the reason phrase, except for 302
(nginx's status line says `Moved Temporarily`, its page `Found`) and 401 (`Authorization
Required`). -/
def pageReason (code : Nat) : Bytes :=
  if code == 302 then b!"Found" else if code == 401 then b!"Authorization Required" else reason code

/-- The statuses nginx has a built-in page for (`ngx_http_error_pages`), plus the two statuses only
leannginx sends (431, 508). For every other status nginx sends no content (`return 418` is an
empty 418). -/
def hasPage (code : Nat) : Bool :=
  [301, 302, 303, 307, 308].contains code || (400 ≤ code && code ≤ 416) || code == 421 ||
    code == 429 || code == 431 || (500 ≤ code && code ≤ 505) || code == 507 || code == 508

/-- nginx's built-in error page. -/
def errorPage (code : Nat) (tokens : Bool) : Bytes :=
  let title := decDigits code ++ (let r := pageReason code; if r.isEmpty then [] else 32 :: r)
  b!"<html>\r\n<head><title>" ++ title ++ b!"</title></head>\r\n<body>\r\n<center><h1>" ++ title ++
  b!"</h1></center>\r\n<hr><center>" ++ serverName tokens ++ b!"</center>\r\n</body>\r\n</html>\r\n"

/-- The `Content-Type` and content of nginx's answer for an error `code`: its built-in page, or
nothing (no type, no content) for a status without one. -/
def errorBody (code : Nat) (tokens : Bool) : Bytes × Bytes :=
  if hasPage code then (b!"text/html", errorPage code tokens) else ([], [])

/-! ## MIME types -/

def builtinTypes : List (Bytes × Bytes) :=
  [(b!"html", b!"text/html"), (b!"htm", b!"text/html"), (b!"shtml", b!"text/html"),
   (b!"css", b!"text/css"), (b!"xml", b!"text/xml"), (b!"txt", b!"text/plain"),
   (b!"md", b!"text/markdown"), (b!"csv", b!"text/csv"),
   (b!"js", b!"application/javascript"), (b!"mjs", b!"application/javascript"),
   (b!"json", b!"application/json"), (b!"wasm", b!"application/wasm"),
   (b!"pdf", b!"application/pdf"), (b!"zip", b!"application/zip"), (b!"gz", b!"application/gzip"),
   (b!"tar", b!"application/x-tar"),
   (b!"gif", b!"image/gif"), (b!"jpeg", b!"image/jpeg"), (b!"jpg", b!"image/jpeg"),
   (b!"png", b!"image/png"), (b!"svg", b!"image/svg+xml"), (b!"svgz", b!"image/svg+xml"),
   (b!"ico", b!"image/x-icon"), (b!"webp", b!"image/webp"), (b!"avif", b!"image/avif"),
   (b!"woff", b!"font/woff"), (b!"woff2", b!"font/woff2"), (b!"ttf", b!"font/ttf"),
   (b!"otf", b!"font/otf"),
   (b!"mp3", b!"audio/mpeg"), (b!"ogg", b!"audio/ogg"), (b!"wav", b!"audio/wav"),
   (b!"mp4", b!"video/mp4"), (b!"webm", b!"video/webm"), (b!"mov", b!"video/quicktime"),
   (b!"glb", b!"model/gltf-binary"), (b!"gltf", b!"model/gltf+json"),
   (b!"obj", b!"text/plain"), (b!"ply", b!"application/octet-stream"),
   (b!"bin", b!"application/octet-stream")]

/-- Extension of the last path segment (lower case), or empty. -/
def extOf (path : Bytes) : Bytes :=
  let last := ((splitOnByte 47 path).getLast?).getD []
  match (splitOnByte 46 last) with
  | [_] | [] => []
  | parts => lowerB (parts.getLast?.getD [])

def mimeFor (types : List (Bytes × Bytes)) (dflt : Bytes) (path : Bytes) : Bytes :=
  let table := if types.isEmpty then builtinTypes else types
  (table.lookup (extOf path)).getD dflt

/-! ## Dates -/

def pad2 (n : Nat) : Bytes := if n < 10 then 48 :: decDigits n else decDigits n

def dayNames : List Bytes := [b!"Sun", b!"Mon", b!"Tue", b!"Wed", b!"Thu", b!"Fri", b!"Sat"]
def monthNames : List Bytes :=
  [b!"Jan", b!"Feb", b!"Mar", b!"Apr", b!"May", b!"Jun", b!"Jul", b!"Aug", b!"Sep", b!"Oct",
   b!"Nov", b!"Dec"]

/-- Days since 1970-01-01 → (year, month 1-12, day 1-31) (H. Hinnant's `civil_from_days`). -/
def civil (days : Nat) : Nat × Nat × Nat :=
  let z := days + 719468
  let era := z / 146097
  let doe := z - era * 146097
  let yoe := (doe - doe / 1460 + doe / 36524 - doe / 146096) / 365
  let doy := doe - (365 * yoe + yoe / 4 - yoe / 100)
  let mp := (5 * doy + 2) / 153
  let d := doy - (153 * mp + 2) / 5 + 1
  let m := if mp < 10 then mp + 3 else mp - 9
  let y := yoe + era * 400 + (if m ≤ 2 then 1 else 0)
  (y, m, d)

/-- IMF-fixdate, e.g. `Sun, 06 Nov 1994 08:49:37 GMT` (times before 1970 clamp to the epoch). -/
def httpDate (t : Int) : Bytes :=
  let s := t.toNat
  let days := s / 86400
  let rem := s % 86400
  let (y, m, d) := civil days
  dayNames.getD ((days + 4) % 7) [] ++ b!", " ++ pad2 d ++ [32] ++ monthNames.getD (m - 1) [] ++
    [32] ++ decDigits y ++ [32] ++ pad2 (rem / 3600) ++ [58] ++ pad2 (rem % 3600 / 60) ++ [58] ++
    pad2 (rem % 60) ++ b!" GMT"

/-- Autoindex style, e.g. `19-Nov-2026 10:00`. -/
def listingDate (t : Int) : Bytes :=
  let s := t.toNat
  let (y, m, d) := civil (s / 86400)
  let rem := s % 86400
  pad2 d ++ [45] ++ monthNames.getD (m - 1) [] ++ [45] ++ decDigits y ++ [32] ++
    pad2 (rem / 3600) ++ [58] ++ pad2 (rem % 3600 / 60)

/-! ## Parsing HTTP dates (RFC 9110 §5.6.7)

A recipient must accept all three formats: IMF-fixdate (`Sun, 06 Nov 1994 08:49:37 GMT`, the only
one this server generates), the obsolete RFC 850 form (`Sunday, 06-Nov-94 08:49:37 GMT`) and C's
asctime (`Sun Nov  6 08:49:37 1994`). Day and month names and `GMT` are case-sensitive, as in the
grammar. The day name is checked for its form only, not against the date (the grammar does not
ask for more). A date that does not exist (`31 Feb`) is not an HTTP-date. -/

/-- Years of the 400-year era, from the day of the era (Hinnant's `civil_from_days`). -/
def yoeOf (doe : Nat) : Nat := (doe - doe / 1460 + doe / 36524 - doe / 146096) / 365

/-- Month of the March-based year, from the day of that year. -/
def mpOf (doy : Nat) : Nat := (5 * doy + 2) / 153

/-- Days since 0000-03-01 → (year, month 1-12, day 1-31) (H. Hinnant's `civil_from_days`;
`civil d = civilZ (d + 719468)`). -/
def civilZ (z : Nat) : Nat × Nat × Nat :=
  let era := z / 146097
  let doe := z - era * 146097
  let yoe := yoeOf doe
  let doy := doe - (365 * yoe + yoe / 4 - yoe / 100)
  let mp := mpOf doy
  let d := doy - (153 * mp + 2) / 5 + 1
  let m := if mp < 10 then mp + 3 else mp - 9
  let y := yoe + era * 400 + (if m ≤ 2 then 1 else 0)
  (y, m, d)

/-- (year, month, day) → days since 0000-03-01 (Hinnant's `days_from_civil`); the inverse of
`civilZ` (`zOfCivil_civilZ`). -/
def zOfCivil (y m d : Nat) : Nat :=
  let y' := if m ≤ 2 then y - 1 else y
  let era := y' / 400
  let yoe := y' - era * 400
  let mp := if m > 2 then m - 3 else m + 9
  let doy := (153 * mp + 2) / 5 + d - 1
  let doe := yoe * 365 + yoe / 4 - yoe / 100 + doy
  era * 146097 + doe

/-- A decimal digit's value. -/
def digitVal? (c : UInt8) : Option Nat := if isDigit c then some (c.toNat - 48) else none

/-- Two digits. -/
def num2? (a b : UInt8) : Option Nat := do
  let x ← digitVal? a; let y ← digitVal? b; pure (x * 10 + y)

/-- Four digits. -/
def num4? (a b c d : UInt8) : Option Nat := do
  let x ← num2? a b; let y ← num2? c d; pure (x * 100 + y)

/-- `Jan` → 1 … `Dec` → 12. -/
def monthNum? (m : Bytes) : Option Nat := (monthNames.idxOf? m).map (· + 1)

/-- Full day names of the RFC 850 format. -/
def longDayNames : List Bytes :=
  [b!"Sunday", b!"Monday", b!"Tuesday", b!"Wednesday", b!"Thursday", b!"Friday", b!"Saturday"]

/-- Seconds since the epoch of a calendar date and time of day (GMT), if the date exists
(`civilZ` gives it back) and the time is in range (second 60: a leap second). -/
def instantOf (y mo d hh mi ss : Nat) : Option Int :=
  if 1 ≤ mo ∧ mo ≤ 12 ∧ 1 ≤ d ∧ d ≤ 31 ∧ (3 ≤ mo ∨ 1 ≤ y) ∧ hh < 24 ∧ mi < 60 ∧ ss ≤ 60 then
    let z := zOfCivil y mo d
    if civilZ z = (y, mo, d) then
      some (((z : Int) - 719468) * 86400 + hh * 3600 + mi * 60 + ss)
    else none
  else none

/-- The time part `HH:MM:SS` and a date: the instant. -/
def instantAt (y mo d : Nat) (h1 h2 n1 n2 s1 s2 : UInt8) : Option Int := do
  let hh ← num2? h1 h2; let mi ← num2? n1 n2; let ss ← num2? s1 s2
  instantOf y mo d hh mi ss

/-- IMF-fixdate: `Sun, 06 Nov 1994 08:49:37 GMT`. -/
def parseImfDate : Bytes → Option Int
  | [a, b, c, 44, 32, d1, d2, 32, m1, m2, m3, 32, y1, y2, y3, y4, 32, h1, h2, 58, n1, n2, 58, s1, s2,
      32, 71, 77, 84] =>
    if dayNames.contains [a, b, c] then do
      let d ← num2? d1 d2; let mo ← monthNum? [m1, m2, m3]; let y ← num4? y1 y2 y3 y4
      instantAt y mo d h1 h2 n1 n2 s1 s2
    else none
  | _ => none

/-- The year of a two-digit RFC 850 year: 70–99 are 1970–1999, 00–69 are 2000–2069. RFC 9110
§5.6.7 asks that no year more than 50 years in the future be read; 2069 is less than 50 years
after every year from 2019 on (`rfc850Year_le`). -/
def rfc850Year (yy : Nat) : Nat := if yy < 70 then 2000 + yy else 1900 + yy

/-- Obsolete RFC 850 date: `Sunday, 06-Nov-94 08:49:37 GMT`. -/
def parseRfc850Date (b : Bytes) : Option Int :=
  match splitFirst 44 b with
  | (dn, some rest) =>
    if longDayNames.contains dn then
      match rest with
      | [32, d1, d2, 45, m1, m2, m3, 45, y1, y2, 32, h1, h2, 58, n1, n2, 58, s1, s2, 32, 71, 77, 84] => do
        let d ← num2? d1 d2; let mo ← monthNum? [m1, m2, m3]; let yy ← num2? y1 y2
        instantAt (rfc850Year yy) mo d h1 h2 n1 n2 s1 s2
      | _ => none
    else none
  | _ => none

/-- asctime date: `Sun Nov  6 08:49:37 1994` (the day is two digits or a space and a digit). -/
def parseAsctimeDate : Bytes → Option Int
  | [a, b, c, 32, m1, m2, m3, 32, d1, d2, 32, h1, h2, 58, n1, n2, 58, s1, s2, 32, y1, y2, y3, y4] =>
    if dayNames.contains [a, b, c] then do
      let d ← if d1 == 32 then digitVal? d2 else num2? d1 d2
      let mo ← monthNum? [m1, m2, m3]; let y ← num4? y1 y2 y3 y4
      instantAt y mo d h1 h2 n1 n2 s1 s2
    else none
  | _ => none

/-- An HTTP-date in any of the three formats, as seconds since the epoch (RFC 9110 §5.6.7).
Spec: `parseHttpDate_httpDate` (every date this server writes reads back as its instant). -/
def parseHttpDate (b : Bytes) : Option Int :=
  parseImfDate b <|> parseRfc850Date b <|> parseAsctimeDate b

/-- nginx's ETag: `"<mtime hex>-<size hex>"`. -/
def etag (size : Nat) (mtime : Int) : Bytes :=
  [34] ++ hexDigitsB mtime.toNat ++ [45] ++ hexDigitsB size ++ [34]

/-! ## Ranges (RFC 9110 §14) -/

/-- What a `Range` field asks of a file: the whole file (no usable `Range`), one range (first and
last byte), several ranges (multipart, `multi`, at least two), or nothing satisfiable (416). -/
inductive RangeRes where
  | full
  | part (first last : Nat)
  | unsat
  | multi (ps : List (Nat × Nat))
  deriving Repr, DecidableEq

def stripPrefix? (p b : Bytes) : Option Bytes := if p.isPrefixOf b then some (b.drop p.length) else none

/-- One `range-spec` of a `bytes` range set (RFC 9110 §14.1.2): `first-last` (`span`, with
`first ≤ last`), `first-` (`tail`) or `-length` (`suffix`). -/
inductive ByteSpec where
  | span (first last : Nat)
  | tail (first : Nat)
  | suffix (len : Nat)
  deriving Repr, DecidableEq

/-- One element of a byte range set, or `none` if it does not match the `int-range` /
`suffix-range` grammar (digits only; a `last` before `first` is invalid, §14.1.1). -/
def parseByteSpec (e : Bytes) : Option ByteSpec :=
  match splitFirst 45 e with
  | (a, some b) =>
    if a.isEmpty then (parseNat? b).map .suffix
    else match parseNat? a with
      | none => none
      | some f =>
        if b.isEmpty then some (.tail f)
        else match parseNat? b with
          | some l => if l < f then none else some (.span f l)
          | none => none
  | _ => none

/-- The first and last byte a range-spec selects in a `size`-byte representation, if it is
satisfiable (§14.1.1: a first position before the end, or a non-zero suffix of a non-empty
representation; a last position past the end, or a suffix longer than the representation, is cut
to it, §14.1.2). -/
def ByteSpec.sel (size : Nat) : ByteSpec → Option (Nat × Nat)
  | .span f l => if f < size && f ≤ l then some (f, min l (size - 1)) else none
  | .tail f => if f < size then some (f, size - 1) else none
  | .suffix n => if n == 0 || size == 0 then none else some (size - min n size, size - 1)

/-- The range-specs of a `Range` field value: `none` when its unit is not `bytes` (compared without
regard to case, §14.1: the field is then ignored) or the range set is empty (`bytes=`, ignored as
nginx does), `some none` when it is `bytes` but the range set is invalid, else the specs in order. The set is a comma-separated list; whitespace around an
element and empty elements are skipped (§5.6.1.2), as nginx does. -/
def rangeSpecs (v : Bytes) : Option (Option (List ByteSpec)) :=
  match splitFirst 61 v with
  | (u, some r) =>
    if lowerB u == b!"bytes" then
      let es := ((splitOnByte 44 r).map trimWS).filter (fun e => !e.isEmpty)
      if es.isEmpty then none else some (es.mapM parseByteSpec)
    else none
  | _ => none

/-- The total length of the parts `(first, last)`. -/
def partsLen (ps : List (Nat × Nat)) : Nat := (ps.map fun p => p.2 + 1 - p.1).sum

/-- At most this many bytes in all are sent as a multipart answer; a request for more gets the
whole file (RFC 9110 §14.2: a server MAY ignore a `Range`). The parts are read into memory to
choose a boundary that does not occur in them. -/
def maxMultipart : Nat := 1048576

/-- The answer for the satisfiable parts of a range set, in the order asked: none is 416, one is a
single part, several are a multipart answer unless together they are longer than the file or
than `maxMultipart` (then the whole file). -/
def rangeOfParts (size : Nat) : List (Nat × Nat) → RangeRes
  | [] => .unsat
  | [p] => .part p.1 p.2
  | p :: q :: rest =>
    if size < partsLen (p :: q :: rest) || maxMultipart < partsLen (p :: q :: rest) then .full
    else .multi (p :: q :: rest)

/-- A `Range` value against a file of `size` bytes. Another unit: the whole file (§14.2, MUST
ignore). An invalid range set: 416 (§14.2 allows a server to reject it; nginx answers 416). Of a
valid set, the satisfiable specs select the parts, in the order asked: none is 416, one is a
single part, several are a multipart answer, unless together they are longer than the file
(nginx's limit against overlapping-range attacks, §14.2) or than `maxMultipart`: then the whole
file. -/
def resolveRange (size : Nat) (spec : Bytes) : RangeRes :=
  match rangeSpecs spec with
  | none => .full
  | some none => .unsat
  | some (some ss) => rangeOfParts size (ss.filterMap (·.sel size))

/-! ## Static file responses -/

structure FileResp where
  status : Nat
  headers : List (Bytes × Bytes)
  /-- `(offset, length)` of the file to send; `none` = no body. -/
  body : Option (Nat × Nat)
  /-- A multipart answer (`multipart/byteranges`): the parts `(first, last)` it carries, in order;
  empty otherwise. Its body and its `Content-Type` and `Content-Length` are built by
  `multipartAnswer` once the parts are read. -/
  parts : List (Nat × Nat) := []
  deriving Repr

/-! ## Conditional requests (RFC 9110 §13) -/

/-- An entity tag without its weakness marker `W/`. -/
def opaqueTag (t : Bytes) : Bytes := (stripPrefix? b!"W/" t).getD t

/-- Is the entity tag weak (`W/"…"`)? -/
def weakTag (t : Bytes) : Bool := isPrefixB b!"W/" t

/-- Strong comparison (RFC 9110 §8.8.3.2): both tags are strong and equal byte for byte. -/
def strongMatch (a b : Bytes) : Bool := !weakTag a && !weakTag b && a == b

/-- Weak comparison (§8.8.3.2): the opaque tags are equal, whether or not either is weak. -/
def weakMatch (a b : Bytes) : Bool := opaqueTag a == opaqueTag b

/-- Split a field value at the commas that are outside double quotes (`q`: inside a quoted
string; `cur`: the member so far, reversed). An entity tag may contain a comma (`etagc` includes
`%x2C`, RFC 9110 §8.8.3), so a list of tags is not split inside one. -/
def splitTags : Bool → Bytes → Bytes → List Bytes
  | _, cur, [] => [cur.reverse]
  | q, cur, c :: cs =>
    if c == 34 then splitTags (!q) (c :: cur) cs
    else if c == 44 && !q then cur.reverse :: splitTags false [] cs
    else splitTags q (c :: cur) cs

/-- The members of an entity-tag list field (`If-Match`, `If-None-Match`): split at commas outside
quoted strings, trimmed, empty members dropped (§5.6.1.2). Spec: `tagList_joinWith`. -/
def tagList (v : Bytes) : List Bytes := ((splitTags false [] v).map trimWS).filter (fun t => !t.isEmpty)

/-- `If-None-Match` matches (§13.1.2): it is `*` or lists a tag weakly equal to `tag`. -/
def etagMatches (inm tag : Bytes) : Bool :=
  (tagList inm).any fun t => weakMatch t tag || t == b!"*"

/-- `If-Match` holds (§13.1.1): it is `*` (the representation exists), or it lists a tag strongly
equal to the representation's (`tag = none`: it has none, so no listed tag matches). -/
def ifMatchHolds (v : Bytes) (tag : Option Bytes) : Bool :=
  (tagList v).any fun t => t == b!"*" || tag.any (strongMatch t)

/-- `If-Range` holds (§13.1.5): an entity tag (it starts with `"` or `W/`) strongly equal to the
file's, or an HTTP-date exactly equal to its `Last-Modified` time `lm` when that time is a strong
validator: at least one second before the response's `Date` `now` (§13.1.5 and §8.8.2.2: a
modification time in the current second may hide a second change in the same second). -/
def ifRangeHolds (ir tag : Bytes) (lm now : Int) : Bool :=
  if ir.head? == some 34 || weakTag ir then strongMatch ir tag
  else parseHttpDate ir == some lm && decide (lm + 1 ≤ now)

/-- The `Last-Modified` time of a file: its modification time, or the response time if that is in
the future (RFC 9110 §8.8.2.1: never later than the message's `Date`). -/
def lastModified (mtime now : Int) : Int := min mtime now

/-- What the preconditions decide (RFC 9110 §13.2.2 steps 1–4). -/
inductive Cond where
  /-- Go on and answer normally. -/
  | proceed
  /-- 304 Not Modified. -/
  | notModified
  /-- 412 Precondition Failed. -/
  | failed
  deriving Repr, DecidableEq

/-- Evaluate `If-Match`, `If-Unmodified-Since`, `If-None-Match` and `If-Modified-Since` for a
representation with entity tag `tag` and modification time `lm` (`none`: it has none). An invalid
date is ignored; `If-Unmodified-Since` only counts without `If-Match`, `If-Modified-Since` only
without `If-None-Match` and only for GET and HEAD. Spec: `fileAnswer_rfc` (R37). -/
def preconditions (method : Bytes) (hs : List (Bytes × Bytes)) (tag : Option Bytes)
    (lm : Option Int) : Cond :=
  let safe := method == b!"GET" || method == b!"HEAD"
  let date (n : Bytes) : Option Int := (header? hs n).bind parseHttpDate
  let pass : Bool :=
    match header? hs b!"if-match" with
    | some v => ifMatchHolds v tag
    | none =>
      match date b!"if-unmodified-since", lm with
      | some d, some t => decide (t ≤ d)
      | _, _ => true
  if !pass then .failed else
  let unchanged : Bool :=
    match header? hs b!"if-none-match" with
    | some v => tag.any (etagMatches v) || (tagList v).contains b!"*"
    | none =>
      safe && match date b!"if-modified-since", lm with
        | some d, some t => decide (t ≤ d)
        | _, _ => false
  if unchanged then (if safe then .notModified else .failed) else .proceed

/-- The `Range` that applies: to GET (RFC 9110 §14.2), and to HEAD, whose head must be the one a GET
would get (§9.3.2: the same header fields, `Content-Length` included, as nginx sends); every other
method gets the whole representation. -/
def rangeFor (req : Request) (size : Nat) : RangeRes :=
  if req.method == b!"GET" || req.method == b!"HEAD" then
    match header? req.headers b!"range" with
    | some r => resolveRange size r
    | none => .full
  else .full

/-- How a file is answered. -/
inductive FileAnswer where
  /-- 200, the whole file. -/
  | whole
  /-- 206, bytes `a` to `b`. -/
  | part (a b : Nat)
  /-- 206, a multipart answer with these parts. -/
  | multi (ps : List (Nat × Nat))
  /-- 416 Range Not Satisfiable. -/
  | unsat
  /-- 304 Not Modified. -/
  | notModified
  /-- 412 Precondition Failed. -/
  | failed
  deriving Repr, DecidableEq

/-- The answer for a file with entity tag `tag` and `Last-Modified` time `lm`. An unsatisfiable
range is 416 before any precondition (§13.2.1: preconditions are ignored when the answer without
them would not be 2xx or 412); then the preconditions; then `If-Range` and `Range`. Spec: equal
to the step-by-step algorithm of RFC 9110 §13.2.2 (`fileAnswer_rfc`, R37). -/
def fileAnswer (req : Request) (size : Nat) (tag : Bytes) (lm now : Int) : FileAnswer :=
  match rangeFor req size with
  | .unsat => .unsat
  | rr =>
    match preconditions req.method req.headers (some tag) (some lm) with
    | .failed => .failed
    | .notModified => .notModified
    | .proceed =>
      match rr with
      | .part a b =>
        match header? req.headers b!"if-range" with
        | some ir => if ifRangeHolds ir tag lm now then .part a b else .whole
        | none => .part a b
      | .multi ps =>
        match header? req.headers b!"if-range" with
        | some ir => if ifRangeHolds ir tag lm now then .multi ps else .whole
        | none => .multi ps
      | _ => .whole

def rangeResponse (mime : Bytes) (size : Nat) (tag lm : Bytes) : RangeRes → FileResp
  | .full =>
    { status := 200, body := some (0, size),
      headers := [(b!"Content-Type", mime), (b!"Last-Modified", lm), (b!"ETag", tag),
                  (b!"Content-Length", decDigits size), (b!"Accept-Ranges", b!"bytes")] }
  | .part a b =>
    { status := 206, body := some (a, b + 1 - a),
      headers := [(b!"Content-Type", mime), (b!"Last-Modified", lm), (b!"ETag", tag),
                  (b!"Content-Length", decDigits (b + 1 - a)),
                  (b!"Content-Range", b!"bytes " ++ decDigits a ++ [45] ++ decDigits b ++ [47] ++ decDigits size)] }
  | .unsat =>
    { status := 416, body := none,
      headers := [(b!"Content-Range", b!"bytes */" ++ decDigits size), (b!"Content-Length", b!"0")] }
  | .multi ps =>
    { status := 206, body := none, parts := ps,
      headers := [(b!"Last-Modified", lm), (b!"ETag", tag)] }

/-- Status, headers and byte range for serving a file of `size` bytes modified at `mtime`, at time
`now`; `tag` is the entity tag its 200 carries (the file's `etag`, or its weak form when the answer
is compressed), so a 304 carries the same one (RFC 9110 §15.4.5). `Last-Modified` is
`lastModified mtime now`, never later than `now`. A 412 and a 416 have no body and say so
(`Content-Length: 0`). -/
def fileResponse (req : Request) (mime : Bytes) (size : Nat) (mtime now : Int) (tag : Bytes) :
    FileResp :=
  let lmT := lastModified mtime now
  let lm := httpDate lmT
  match fileAnswer req size tag lmT now with
  | .notModified => { status := 304, headers := [(b!"Last-Modified", lm), (b!"ETag", tag)], body := none }
  | .failed => { status := 412, headers := [(b!"Content-Length", b!"0")], body := none }
  | .unsat => rangeResponse mime size tag lm .unsat
  | .part a b => rangeResponse mime size tag lm (.part a b)
  | .multi ps => rangeResponse mime size tag lm (.multi ps)
  | .whole => rangeResponse mime size tag lm .full

/-! ## gzip (the compressor itself is lean-zip's, with its roundtrip theorem) -/

/-- A `q=0` parameter (RFC 9110 §12.4.2 `qvalue` zero: `0`, `0.`, `0.0`, `0.00`, `0.000`), after
lower-casing and trimming: the client refuses the coding it is attached to. -/
def qZero (p : Bytes) : Bool :=
  match p with
  | 113 :: 61 :: 48 :: rest =>
    match rest with
    | [] => true
    | 46 :: ds => ds.length ≤ 3 && ds.all (· == 48)
    | _ => false
  | _ => false

/-- The codings of all `Accept-Encoding` fields, each with its parameters (lower case, trimmed). -/
def aeItems (hs : List (Bytes × Bytes)) : List (Bytes × List Bytes) :=
  (headerVals hs b!"accept-encoding").flatMap fun v =>
    (splitOnByte 44 v).filterMap fun item =>
      match (splitOnByte 59 item).map (fun p => lowerB (trimWS p)) with
      | coding :: params => some (coding, params)
      | [] => none

/-- Is an `Accept-Encoding` item refused by a `q=0` parameter? -/
def aeRefused (params : List Bytes) : Bool := params.any qZero

/-- Does the client accept gzip (RFC 9110 §12.5.3)? If `gzip` is listed, it decides: every `gzip`
item must be without `q=0` (`gzip;q=0, *` refuses gzip, since `*` only stands for codings not
listed). Otherwise a `*` without `q=0` accepts it. -/
def acceptsGzip (hs : List (Bytes × Bytes)) : Bool :=
  let items := aeItems hs
  if items.any (·.1 == b!"gzip") then items.all fun i => i.1 != b!"gzip" || !aeRefused i.2
  else items.any fun i => i.1 == b!"*" && !aeRefused i.2

/-- The MIME type without parameters, lower case. -/
def mimeBase (m : Bytes) : Bytes := lowerB (trimWS (splitFirst 59 m).1)

/-- The largest file compressed on the fly, in bytes (1 MiB). Compression holds the whole file
and lean-zip's working state in memory, about five times the file's size, so each request for a
large compressible file costs that much; without a limit, a few dozen parallel requests for a
10 MB HTML file take gigabytes. Larger files are sent uncompressed. (The same size is the
small-file cache's limit, so every compressed file is also cached and compressed only once.) -/
def gzipMaxSize : Nat := 1048576

/-- nginx's rule for compressing a response: `gzip on`, the client accepts gzip, the type is
`text/html` or listed in `gzip_types` (or `gzip_types *`), the body is at least
`gzip_min_length` bytes (default 20), and no byte range was asked for. Unlike nginx, which
compresses as it streams, files larger than `gzipMaxSize` are not compressed. -/
def gzipApplies (eff : Settings) (req : Request) (mime : Bytes) (size : Nat) : Bool :=
  let types := eff.gzipTypes.getD []
  let m := mimeBase mime
  eff.gzip.getD false && acceptsGzip req.headers &&
    (m == b!"text/html" || types.contains m || types.contains b!"*") &&
    size ≥ eff.gzipMinLength.getD 20 && size ≤ gzipMaxSize &&
    (header? req.headers b!"range").isNone

/-- Weak ETag for a compressed representation (as nginx does). -/
def weakEtag (tag : Bytes) : Bytes := if isPrefixB b!"W/" tag then tag else b!"W/" ++ tag

/-! ## Autoindex -/

structure Entry where
  name : Bytes
  isDir : Bool
  size : Nat
  mtime : Int
  deriving Repr

def padTo (n : Nat) (b : Bytes) : Bytes := b ++ List.replicate (n - b.length) 32

/-- Directories first, then by name (byte order). -/
def entryLe (a b : Entry) : Bool :=
  if a.isDir != b.isDir then a.isDir else decide (a.name.toArray ≤ b.name.toArray)

/-- The link to a listed entry: its name as one encoded segment (`/` added for a directory). -/
def autoindexHref (e : Entry) : Bytes := percentEncodeSeg e.name ++ (if e.isDir then [47] else [])

/-- One line of a listing: the link, the (escaped, shortened) name, the date and the size. -/
def autoindexRow (e : Entry) : Bytes :=
  let n := if e.isDir then e.name ++ [47] else e.name
  let shown := if n.length > 50 then n.take 47 ++ b!"..>" else n
  b!"<a href=\"" ++ autoindexHref e ++ b!"\">" ++ htmlEscape shown ++ b!"</a>" ++
    List.replicate (51 - shown.length) 32 ++ listingDate e.mtime ++
    (let sz := if e.isDir then b!"-" else decDigits e.size; List.replicate (20 - min 20 sz.length) 32 ++ sz) ++ crlf

/-- nginx-style `Index of /dir/` page. Names are URL-encoded in links and HTML-escaped as text. -/
def autoindexPage (uri : Bytes) (es : List Entry) : Bytes :=
  let es := (es.filter fun e => e.name.head? != some 46).mergeSort entryLe
  let title := b!"Index of " ++ htmlEscape uri
  let row := autoindexRow
  b!"<html>\r\n<head><title>" ++ title ++ b!"</title></head>\r\n<body>\r\n<h1>" ++ title ++
    b!"</h1><hr><pre><a href=\"../\">../</a>\r\n" ++ es.flatMap row ++ b!"</pre><hr></body>\r\n</html>\r\n"

end LeanNginx
