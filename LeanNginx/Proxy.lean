import LeanNginx.Serve
import LeanNginx.Chunked
/-!
# Reverse proxy wire format (pure)

The request sent to an upstream (`upstreamHead`), the upstream's response head
(`parseUpstreamHead`, `upstreamFraming`), the head relayed to the client (`clientFields`), and how
the upstream's body is relayed (`RelaySt`): exactly `Content-Length` bytes (`relayCounted`),
decoded from `Transfer-Encoding: chunked` by the strict decoder of request bodies (`ChunkSt`), or
up to the upstream's close. `Dechunk` is the earlier, lenient decoder; the shell no longer uses it. Specs in
`LeanNginx/SpecServe.lean`.
-/
namespace LeanNginx

/-! ## The request to the upstream -/

/-- Fields never forwarded to the upstream: the hop-by-hop fields of RFC 9110 §7.6.1, plus the
ones the proxy sets itself (`Host`, `Content-Length`) and `Expect` (the proxy has read the body). -/
def hopByHop : List Bytes :=
  [b!"connection", b!"keep-alive", b!"proxy-connection", b!"te", b!"trailer",
   b!"transfer-encoding", b!"upgrade", b!"host", b!"content-length", b!"expect"]

/-- The field name as it is rendered on the wire, lower-cased (for comparisons). -/
def wireName (n : Bytes) : Bytes := lowerB (cleanName n)

/-- The field names listed in `Connection` (RFC 9110 §7.6.1: hop-by-hop for this connection). -/
def connTokens (hs : List (Bytes × Bytes)) : List Bytes :=
  (hs.filter (fun f => wireName f.1 == b!"connection")).flatMap fun f =>
    (splitOnByte 44 f.2).map fun t => lowerB (trimWS t)

/-- Client fields that may be forwarded: no hop-by-hop field and no field named in `Connection`. -/
def forwardable (hs : List (Bytes × Bytes)) : List (Bytes × Bytes) :=
  hs.filter fun f => !hopByHop.contains (wireName f.1) && !(connTokens hs).contains (wireName f.1)

/-- Methods whose request carries content by definition: they get `Content-Length: 0` when the
body is empty (RFC 9110 §8.6). -/
def needsLength (method : Bytes) : Bool :=
  method == b!"POST" || method == b!"PUT" || method == b!"PATCH"

/-- `Host` for the upstream, from the configuration (`proxy_pass http://host:port`). -/
def upstreamHost (up : Upstream) : Bytes :=
  ofStr up.host ++ (if up.port == 80 then [] else 58 :: decDigits up.port)

/-- The fields sent to the upstream: `Host` (from the configuration), `Connection: close`,
`Content-Length` when there is a body (or the method needs one), then the forwardable client
fields. -/
def upstreamFields (host method : Bytes) (hs : List (Bytes × Bytes)) (bodyLen : Nat) :
    List (Bytes × Bytes) :=
  [(b!"Host", host), (b!"Connection", b!"close")] ++
  (if bodyLen > 0 || needsLength method then [(b!"Content-Length", decDigits bodyLen)] else []) ++
  forwardable hs

/-- The request line sent to the upstream: the proxy's own version, HTTP/1.1 (RFC 9112 §2.3: an
intermediary sends its own version), with `Connection: close` in the fields, so the upstream
closes after answering (nginx with `proxy_http_version 1.1` and no upstream keep-alive). -/
def upstreamLine (method target : Bytes) : Bytes :=
  method ++ [32] ++ target ++ b!" HTTP/1.1" ++ crlf

/-- The request head sent to the upstream (HTTP/1.1 with `Connection: close`, so the upstream
closes after answering); the body (`bodyLen` bytes) follows it. -/
def upstreamHead (method target host : Bytes) (hs : List (Bytes × Bytes)) (bodyLen : Nat) : Bytes :=
  upstreamLine method target ++ (upstreamFields host method hs bodyLen).flatMap renderField ++ crlf

/-! ## The upstream's response head -/

/-- `HTTP/1.x SP 3DIGIT …` then fields. Status 100–599 (RFC 9112 §4); every field line must be
`token ":" value` with a legal value, else the head is refused (502). Names are lower-cased. -/
def parseUpstreamHead (head : Bytes) : Option (Nat × List (Bytes × Bytes)) :=
  match headLines head with
  | [] => none
  | line :: rest =>
    match splitFirst 32 line with
    | (ver, some r) =>
      if ver.length == 8 && isPrefixB b!"HTTP/1." ver && (ver.drop 7).all isDigit then
        let digits := (splitFirst 32 r).1
        match parseNat? digits with
        | some code =>
          if digits.length == 3 && 100 ≤ code && code ≤ 599 then
            (parseFields rest).map fun hs => (code, hs)
          else none
        | none => none
      else none
    | _ => none

/-- How the upstream's body is framed (RFC 9112 §6.3). -/
inductive UpFrame where
  /-- No body (1xx, 204, 304). -/
  | none
  /-- Exactly `n` bytes. -/
  | length (n : Nat)
  /-- `Transfer-Encoding: chunked`: decoded by the strict decoder (`RelaySt.chunks`). -/
  | chunked
  /-- Up to the upstream's close. -/
  | close
  deriving Repr, DecidableEq

/-- The framing of an upstream response, or `none` for a response the proxy refuses (502):
any transfer coding other than a single `chunked`, `Transfer-Encoding` together with
`Content-Length`, or `Content-Length` values that are invalid or disagree. -/
def upstreamFraming (code : Nat) (hs : List (Bytes × Bytes)) : Option UpFrame :=
  let te := headerVals hs b!"transfer-encoding"
  let cls := headerVals hs b!"content-length"
  if bodyless code then some .none
  else if !te.isEmpty then
    if te.map (fun v => lowerB (trimWS v)) == [b!"chunked"] && cls.isEmpty then some .chunked else none
  else match cls with
    | [] => some .close
    | v :: vs =>
      match parseNat? v with
      | some n => if vs.all (· == v) then some (.length n) else none
      | none => none

/-- An upstream response head, judged. -/
inductive UpVerdict where
  /-- A 1xx interim response (not 101): the final response follows. It is relayed to an HTTP/1.1
  client (`interimWire`, RFC 9110 §15.2) and never taken as the final response. -/
  | interim (code : Nat) (hs : List (Bytes × Bytes))
  /-- The final response: status (200–599), fields, body framing. -/
  | final (code : Nat) (hs : List (Bytes × Bytes)) (fr : UpFrame)
  /-- Unparseable, framed ambiguously, or an HTTP/1.0 response with `Transfer-Encoding`: 502. -/
  | bad
  deriving DecidableEq

def upstreamVerdict (head : Bytes) : UpVerdict :=
  match parseUpstreamHead head with
  | none => .bad
  | some (code, hs) =>
    -- 101 would switch protocols, but the proxy never asks for an upgrade (`Upgrade` is not
    -- forwarded): an upstream that sends one is broken (502).
    if code < 200 then (if code == 101 then .bad else .interim code hs)
    -- RFC 9112 §6.1: an HTTP/1.0 message with Transfer-Encoding has faulty framing (nginx: 502)
    else if isPrefixB b!"HTTP/1.0" head && !(headerVals hs b!"transfer-encoding").isEmpty then .bad
    else match upstreamFraming code hs with
      | some fr => .final code hs fr
      | none => .bad

/-- How reading the upstream's response head can fail. -/
inductive UpFailure where
  | timeout
  | closed
  | tooLarge
  | bad
  deriving Repr, DecidableEq

/-- The status for an upstream that failed before its head was relayed: 504 when it timed out,
502 otherwise (nginx). -/
def upstreamErrorCode : UpFailure → Nat
  | .timeout => 504
  | _ => 502

/-- At most this many interim (1xx) responses are skipped before the upstream counts as broken. -/
def maxInterim : Nat := 8

/-- Can the client tell where the relayed body ends without the connection closing? -/
def UpFrame.delimited : UpFrame → Bool
  | .none | .length _ => true
  | _ => false

/-- Upstream fields never relayed: hop-by-hop ones, the framing (the proxy sets its own),
and the ones the proxy sets itself. -/
def hiddenUpstream : List Bytes :=
  [b!"connection", b!"keep-alive", b!"proxy-connection", b!"te", b!"trailer", b!"upgrade",
   b!"transfer-encoding", b!"content-length", b!"date", b!"server", b!"x-accel-redirect"]

/-- Upstream fields relayed to the client: none of `hiddenUpstream`, none named in the upstream's
`Connection`. -/
def relayable (hs : List (Bytes × Bytes)) : List (Bytes × Bytes) :=
  hs.filter fun f => !hiddenUpstream.contains (wireName f.1) && !(connTokens hs).contains (wireName f.1)

/-- Not a framing field (`Content-Length`, `Transfer-Encoding`): only the proxy frames the
client's response. -/
def notFraming (f : Bytes × Bytes) : Bool :=
  wireName f.1 != b!"content-length" && wireName f.1 != b!"transfer-encoding"

/-- The client's response fields for a proxied answer: base fields, the relayable upstream
fields, `Content-Length` when the upstream's body has a known length (also for HEAD, as the
upstream stated it), `add_header` (nginx applies it to proxied responses too; framing fields
excluded), and `Connection`. -/
def clientFields (base : List (Bytes × Bytes)) (code : Nat) (hs : List (Bytes × Bytes))
    (fr : UpFrame) (adds : List (Bytes × Bytes)) (keep : Bool) : List (Bytes × Bytes) :=
  base ++ relayable hs ++
  (match fr with | .length n => [(b!"Content-Length", decDigits n)] | _ => []) ++
  (addFor adds code).filter notFraming ++ [connHeader keep]

/-- How many body bytes go to the client. -/
inductive RelayMode where
  | nothing
  | exactly (n : Nat)
  | dechunk
  | untilClose
  deriving Repr, DecidableEq

def relayMode (head : Bool) : UpFrame → RelayMode
  | .none => .nothing
  | .length n => if head then .nothing else .exactly n
  | .chunked => if head then .nothing else .dechunk
  | .close => if head then .nothing else .untilClose

/-- How many bytes of a `size`-byte read a counted relay with `left` bytes to go sends. -/
def relayTake (left size : Nat) : Nat := min left size

/-- What a counted relay sends of `chunks` as they arrive: at most `n` bytes in all. -/
def relayCounted : Nat → List Bytes → Bytes
  | _, [] => []
  | n, c :: cs => c.take (relayTake n c.length) ++ relayCounted (n - relayTake n c.length) cs

/-! ## Reading the upstream's response head -/

/-- nginx's default `proxy_read_timeout` (60 s): the upstream's head must arrive within it, and
each later read of its body must finish within it. -/
def upstreamTimeoutMs : Nat := 60000

/-- What the bytes read from the upstream so far hold. -/
inductive UpHeadStep where
  /-- A whole head (the bytes before the empty line) and the bytes after the empty line. -/
  | head (h rest : ByteArray)
  /-- The head is longer than `maxHead` (502). -/
  | tooLarge
  /-- No complete head yet: read more and look again from `scan`. -/
  | more (scan : Nat)

/-- Look for the end of the upstream's response head in `buf`, from `scan` (`findHeadEndFrom`,
the request side's search; only the last two bytes of a previous read can start the empty line). -/
def upHeadStep (buf : ByteArray) (scan : Nat) : UpHeadStep :=
  match findHeadEndFrom buf scan with
  | some (h, b) => if h > maxHead then .tooLarge else .head (buf.extract 0 h) (buf.extract b buf.size)
  | none => if buf.size > maxHead then .tooLarge else .more (buf.size - min buf.size 2)

/-! ## Relaying the upstream's body to the client

`Main.relayLoop` only moves bytes: it feeds each piece it reads from the upstream to
`RelaySt.feed`, sends what that says, and reads again while the state is `waiting`. -/

/-- Where relaying an upstream body is. -/
inductive RelaySt where
  /-- `left` more bytes of a body of known length. -/
  | counted (left : Nat)
  /-- In a chunked body, decoded by the strict decoder of request bodies (`ChunkSt`). -/
  | chunks (st : ChunkSt)
  /-- A body that ends when the upstream closes. -/
  | toClose
  /-- The body is complete. -/
  | finished
  /-- The upstream's chunked encoding is malformed: stop, incomplete. -/
  | broken
  deriving Repr, DecidableEq, Inhabited

/-- The state a relay starts in (`relayMode`): nothing to relay is complete at once. -/
def RelaySt.start : RelayMode → RelaySt
  | .nothing => .finished
  | .exactly n => if n == 0 then .finished else .counted n
  | .dechunk => .chunks .start
  | .untilClose => .toClose

/-- Does the relay read more from the upstream? -/
def RelaySt.waiting : RelaySt → Bool
  | .counted _ | .chunks _ | .toClose => true
  | _ => false

/-- Did the relay send the whole body, as its framing delimits it? -/
def RelaySt.complete : RelaySt → Bool
  | .finished => true
  | _ => false

/-- What to send the client of a piece read from the upstream. -/
inductive RelayOut where
  /-- The piece's first `k` bytes, unchanged. -/
  | prefix (k : Nat)
  /-- These decoded data bytes. -/
  | data (b : Bytes)
  deriving Repr, DecidableEq

/-- The bytes `out` sends of the piece `d`. -/
def RelayOut.bytes (d : ByteArray) : RelayOut → Bytes
  | .prefix k => d.data.toList.take k
  | .data b => b

/-- One piece from the upstream: the next state and what to send. A counted body sends at most the
bytes still owed and is finished when none are; a chunked one sends the data the decoder found and
is finished exactly when the decoder reaches the end of the body (`broken` when it refuses the
encoding); a close-delimited one sends everything. A relay that is not waiting sends nothing. -/
def RelaySt.feed : RelaySt → ByteArray → RelaySt × RelayOut
  | .counted left, d =>
    let k := relayTake left d.size
    (if left ≤ k then .finished else .counted (left - k), .prefix k)
  | .chunks st, d =>
    let r := st.feed d.data.toList
    (if r.1 = .done then .finished else if r.1 = .err then .broken else .chunks r.1, .data r.2.1)
  | .toClose, d => (.toClose, .prefix d.size)
  | s, _ => (s, .prefix 0)

/-- The relay after the upstream closed its connection: a body that ends at the close is complete
(RFC 9112 §6.3 rule 8); a counted or chunked body that has not ended is cut short (`broken`,
RFC 9112 §8: incomplete); a finished or broken relay stays as it is. -/
def RelaySt.close : RelaySt → RelaySt
  | .toClose => .finished
  | .finished => .finished
  | _ => .broken

/-! ## Re-framing a body of unknown length for the client (RFC 9112 §7.1, §8)

An upstream body that is chunked or ends at the upstream's close has no length the client could
check. To an HTTP/1.1 client the proxy sends it chunked (as nginx does): every piece of data it
relays is one chunk, and the last chunk (`0` CRLF CRLF) follows only when the upstream's body
ended as its framing says. If the upstream breaks off, or its chunked encoding is bad, the
connection is closed without the last chunk, so the client sees an incomplete message
(`relayChunkedWire_complete`, `relayChunkedWire_cut`). An HTTP/1.0 client gets the bytes as they
are and the close, as before. -/

/-- Does the client get the upstream's body chunked? An HTTP/1.1 client, a body to send (not
HEAD), and an upstream body without a length (`chunked`, or until the close). -/
def chunkOut (minor : Nat) (head : Bool) (fr : UpFrame) : Bool :=
  minor != 0 && !head && (fr == .chunked || fr == .close)

/-- The client's response fields for a proxied answer: `clientFields`, and
`Transfer-Encoding: chunked` when the body is re-framed (`chunkOut`). -/
def relayFields (base : List (Bytes × Bytes)) (code : Nat) (hs : List (Bytes × Bytes))
    (fr : UpFrame) (adds : List (Bytes × Bytes)) (keep chunked : Bool) : List (Bytes × Bytes) :=
  clientFields base code hs fr adds keep ++
    (if chunked then [(b!"Transfer-Encoding", b!"chunked")] else [])

/-- The size line of a chunk of `n` bytes: lower-case hex digits and CRLF. -/
def chunkHead (n : Nat) : Bytes := hexDigitsB n ++ crlf

/-- One relayed piece of data as a chunk: size line, data, CRLF; nothing for no data (a chunk of
size 0 would end the body). -/
def chunkWire (d : Bytes) : Bytes := if d.isEmpty then [] else chunkHead d.length ++ d ++ crlf

/-- The last chunk and the empty trailer section: the end of a chunked body. -/
def lastChunk : Bytes := b!"0" ++ crlf ++ crlf

/-- One piece from the upstream, for a client that gets the body chunked: the next state, the
data as a chunk, and the last chunk when the body ends with this piece. -/
def RelaySt.feedChunked (st : RelaySt) (d : ByteArray) : RelaySt × Bytes :=
  let r := st.feed d
  (r.1, chunkWire (r.2.bytes d) ++ (if r.1.complete then lastChunk else []))

/-- The upstream closed: for a chunked client, the last chunk when the close ends the body. -/
def RelaySt.eofChunked (st : RelaySt) : RelaySt × Bytes :=
  (st.close, if st.waiting && st.close.complete then lastChunk else [])

/-! ## `Transfer-Encoding: chunked` (RFC 9112 §7.1) -/

/-- Incremental decoder state. -/
inductive Dechunk where
  /-- Reading a chunk size: value so far, digits so far. -/
  | size (acc : Nat) (digits : Nat)
  /-- In the chunk extension (or the CR) after the size, up to LF. -/
  | ext (acc : Nat)
  /-- In chunk data, `left` (≥ 1) bytes to go. -/
  | data (left : Nat)
  /-- After chunk data: CR LF (or LF). -/
  | dataCR
  | dataLF
  /-- In the trailer section; `bol`: at the beginning of a line. -/
  | trailer (bol : Bool)
  | done
  | err
  deriving Repr, DecidableEq, Inhabited

/-- At most 16 hex digits of chunk size. -/
def maxChunkDigits : Nat := 16

def Dechunk.afterSize (acc : Nat) : Dechunk := if acc == 0 then .trailer true else .data acc

/-- One byte: the next state and the data byte it yields, if any. -/
def Dechunk.step : Dechunk → UInt8 → Dechunk × Option UInt8
  | .size acc n, c =>
    match hexVal? c with
    | some v => (if n < maxChunkDigits then .size (acc * 16 + v) (n + 1) else .err, none)
    | none =>
      if n == 0 then (.err, none)
      else if c == 10 then (Dechunk.afterSize acc, none)
      else if c == 13 || c == 59 || c == 32 || c == 9 then (.ext acc, none)
      else (.err, none)
  | .ext acc, c => (if c == 10 then Dechunk.afterSize acc else .ext acc, none)
  | .data left, c => (if left ≤ 1 then .dataCR else .data (left - 1), some c)
  | .dataCR, c => (if c == 13 then .dataLF else if c == 10 then .size 0 0 else .err, none)
  | .dataLF, c => (if c == 10 then .size 0 0 else .err, none)
  | .trailer bol, c =>
    (if c == 10 then (if bol then .done else .trailer true)
     else if c == 13 then .trailer bol else .trailer false, none)
  | .done, _ => (.done, none)
  | .err, _ => (.err, none)

/-- Feed bytes (tail-recursive; `acc` is the output so far, reversed). -/
def Dechunk.feedAux : Dechunk → Bytes → Bytes → Dechunk × Bytes
  | s, [], acc => (s, acc.reverse)
  | s, c :: cs, acc =>
    match s.step c with
    | (s', some b) => feedAux s' cs (b :: acc)
    | (s', none) => feedAux s' cs acc

/-- Feed bytes: the new state and the decoded data bytes. -/
def Dechunk.feed (s : Dechunk) (bs : Bytes) : Dechunk × Bytes := s.feedAux bs []

def Dechunk.start : Dechunk := .size 0 0

/-- The value of a run of hex digits. -/
def hexNum (ds : Bytes) : Nat := ds.foldl (fun a c => a * 16 + (hexVal? c).getD 0) 0

/-- One chunk on the wire: size digits, CRLF, data, CRLF. -/
def encodeChunk (ds data : Bytes) : Bytes := ds ++ crlf ++ data ++ crlf

end LeanNginx
