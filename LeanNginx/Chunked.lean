import LeanNginx.Response
/-!
# Chunked request bodies (RFC 9112 §7.1), strictly

A request with `Transfer-Encoding: chunked` (`Request.chunked`, see `bodyFraming`) carries its body
as chunks:

```
chunked-body   = *chunk last-chunk trailer-section CRLF
chunk          = chunk-size [ chunk-ext ] CRLF chunk-data CRLF
chunk-size     = 1*HEXDIG
last-chunk     = 1*("0") [ chunk-ext ] CRLF
chunk-ext      = *( BWS ";" BWS chunk-ext-name [ BWS "=" BWS chunk-ext-val ] )
trailer-section = *( field-line CRLF )
```

`ChunkSt.step` reads it one byte at a time. It is strict where laxness lets a front proxy and this
server disagree about where a request ends (request smuggling, CWE-444):

* every line ends with CR LF; a bare LF (or a bare CR) is an error,
* a chunk size is 1 to 16 hex digits (`maxSizeDigits`), nothing else before the extension,
* chunk extensions follow the grammar above (names are tokens, values tokens or quoted strings)
  and are ignored; at most `maxExt` bytes per line,
* the trailer section is parsed (`token ":" field-bytes CRLF` per line, at most `maxTrailer`
  bytes) and dropped: it is never merged into the request's header fields,
* nothing after the final CRLF is looked at (`ChunkSt.feed` stops at `.done`).

`chunkFeed` is what the shell calls with each piece it reads: it counts the decoded bytes against
`client_max_body_size` (413 as soon as the decoded bytes plus the size of the chunk being read
exceed it). The specification is `LeanNginx/SpecChunked.lean`: the decoder accepts exactly the
encodings `chunkedWire` produces (sound and complete), so the end it finds is the only one the
grammar allows; feeding piece by piece equals feeding the whole stream.
-/
namespace LeanNginx

/-! ## Chunk extensions -/

/-- Where the chunk-extension grammar is. -/
inductive ExtSt where
  /-- Expecting BWS or `;` (after the size, after a value, or after BWS). -/
  | ws
  /-- After `;`: BWS, then a name. -/
  | semi
  /-- In a name. -/
  | name
  /-- BWS after a name: `=` or `;` must follow. -/
  | nameWs
  /-- After `=`: BWS, then a token or a quoted string. -/
  | eq
  /-- In a token value. -/
  | tok
  /-- In a quoted string. -/
  | quoted
  /-- After a backslash in a quoted string. -/
  | esc
  /-- After the closing quote. -/
  | qEnd
  deriving Repr, DecidableEq, Inhabited

/-- `qdtext` (RFC 9110 §5.6.4): HTAB, SP, `!`, `#`–`[`, `]`–`~`, obs-text. -/
def qdtext (c : UInt8) : Bool :=
  c == 9 || c == 32 || c == 33 || (35 ≤ c && c ≤ 91) || (93 ≤ c && c ≤ 126) || 128 ≤ c

/-- A byte a quoted-pair may escape: HTAB, SP, VCHAR, obs-text. -/
def qpByte (c : UInt8) : Bool := c == 9 || (32 ≤ c && c != 127)

/-- One byte of a chunk extension; `none` if the grammar does not allow it there. -/
def extStep : ExtSt → UInt8 → Option ExtSt
  | .ws, c => if isWS c then some .ws else if c == 59 then some .semi else none
  | .semi, c => if isWS c then some .semi else if isTChar c then some .name else none
  | .name, c =>
    if isTChar c then some .name else if isWS c then some .nameWs
    else if c == 61 then some .eq else if c == 59 then some .semi else none
  | .nameWs, c =>
    if isWS c then some .nameWs else if c == 61 then some .eq
    else if c == 59 then some .semi else none
  | .eq, c =>
    if isWS c then some .eq else if isTChar c then some .tok
    else if c == 34 then some .quoted else none
  | .tok, c =>
    if isTChar c then some .tok else if isWS c then some .ws
    else if c == 59 then some .semi else none
  | .quoted, c =>
    if c == 34 then some .qEnd else if c == 92 then some .esc
    else if qdtext c then some .quoted else none
  | .esc, c => if qpByte c then some .quoted else none
  | .qEnd, c => if isWS c then some .ws else if c == 59 then some .semi else none

/-- Can the size line end (CR LF) here? After a name, a token or a quoted string. -/
def extEnd : ExtSt → Bool
  | .name | .tok | .qEnd => true
  | _ => false

/-- Run the extension grammar over bytes. -/
def extRun : ExtSt → Bytes → Option ExtSt
  | e, [] => some e
  | e, c :: cs => match extStep e c with
    | some e' => extRun e' cs
    | none => none

/-- At most this many hex digits of chunk size (2^64 - 1); a longer size is an error. -/
def maxSizeDigits : Nat := 16

/-- At most this many bytes of chunk extension per size line. -/
def maxExt : Nat := 4096

/-- At most this many bytes of trailer fields (names, colons and values). -/
def maxTrailer : Nat := 32768

/-! ## The decoder -/

/-- Decoder state. -/
inductive ChunkSt where
  /-- Reading a chunk size: its value so far and how many digits. -/
  | size (acc : Nat) (digits : Nat)
  /-- In the chunk extension after a size of `acc`: grammar state, bytes so far. -/
  | ext (acc : Nat) (e : ExtSt) (len : Nat)
  /-- After the CR that ends a size line. -/
  | sizeLF (acc : Nat)
  /-- In chunk data, `left` (≥ 1) bytes to go. -/
  | data (left : Nat)
  /-- After chunk data: its CR, then its LF. -/
  | dataCR
  | dataLF
  /-- At the start of a trailer line (or of the final CRLF); `len` trailer bytes so far. -/
  | tLine (len : Nat)
  /-- In a trailer field name, in its value, after its CR. -/
  | tName (len : Nat)
  | tValue (len : Nat)
  | tLF (len : Nat)
  /-- After the CR of the final empty line. -/
  | endLF
  /-- The body ended (after the final CRLF). -/
  | done
  /-- Malformed. -/
  | err
  deriving Repr, DecidableEq, Inhabited

def ChunkSt.start : ChunkSt := .size 0 0

/-- The decoder has stopped: it reads no more bytes. -/
def ChunkSt.stopped : ChunkSt → Bool
  | .done | .err => true
  | _ => false

/-- The size line ended (CR LF) with size `acc`: data, or the trailer section after `0`. -/
def ChunkSt.afterSize (acc : Nat) : ChunkSt := if acc == 0 then .tLine 0 else .data acc

/-- One byte: the next state and the data byte it carries, if any. -/
def ChunkSt.step : ChunkSt → UInt8 → ChunkSt × Option UInt8
  | .size acc n, c =>
    match hexVal? c with
    | some v => (if n < maxSizeDigits then .size (acc * 16 + v) (n + 1) else .err, none)
    | none =>
      if n == 0 then (.err, none)
      else if c == 13 then (.sizeLF acc, none)
      else match extStep .ws c with
        | some e => (.ext acc e 1, none)
        | none => (.err, none)
  | .ext acc e len, c =>
    if c == 13 then (if extEnd e then .sizeLF acc else .err, none)
    else if len < maxExt then
      match extStep e c with
      | some e' => (.ext acc e' (len + 1), none)
      | none => (.err, none)
    else (.err, none)
  | .sizeLF acc, c => (if c == 10 then ChunkSt.afterSize acc else .err, none)
  | .data left, c => (if left ≤ 1 then .dataCR else .data (left - 1), some c)
  | .dataCR, c => (if c == 13 then .dataLF else .err, none)
  | .dataLF, c => (if c == 10 then .size 0 0 else .err, none)
  | .tLine len, c =>
    if c == 13 then (.endLF, none)
    else if isTChar c && len < maxTrailer then (.tName (len + 1), none)
    else (.err, none)
  | .tName len, c =>
    if (isTChar c || c == 58) && len < maxTrailer then
      (if c == 58 then .tValue (len + 1) else .tName (len + 1), none)
    else (.err, none)
  | .tValue len, c =>
    if c == 13 then (.tLF len, none)
    else if fieldByteOk c && len < maxTrailer then (.tValue (len + 1), none)
    else (.err, none)
  | .tLF len, c => (if c == 10 then .tLine len else .err, none)
  | .endLF, c => (if c == 10 then .done else .err, none)
  | .done, _ => (.done, none)
  | .err, _ => (.err, none)

/-- Feed bytes until the decoder stops; `out` is the data so far (reversed), `n` the bytes
consumed so far. Tail-recursive. -/
def ChunkSt.run : ChunkSt → Bytes → Bytes → Nat → ChunkSt × Bytes × Nat
  | s, [], out, n => (s, out.reverse, n)
  | s, c :: cs, out, n =>
    if s.stopped then (s, out.reverse, n)
    else match s.step c with
      | (s', some b) => run s' cs (b :: out) (n + 1)
      | (s', none) => run s' cs out (n + 1)

/-- Feed bytes: the new state, the decoded data bytes, and how many bytes were consumed (all of
them, unless the decoder stopped: then the bytes after the stop are not looked at). -/
def ChunkSt.feed (s : ChunkSt) (bs : Bytes) : ChunkSt × Bytes × Nat := s.run bs [] 0

/-- The size of the chunk being read that is not decoded yet (0 outside a chunk): counted
against the body limit before its data arrives. -/
def ChunkSt.pending : ChunkSt → Nat
  | .size acc _ | .ext acc _ _ | .sizeLF acc => acc
  | .data left => left
  | _ => 0

/-! ## Reading a chunked request body -/

/-- Where reading a chunked body is after a piece of input. -/
inductive BodyStep where
  /-- More bytes are needed: the decoder state and the number of body bytes decoded so far. -/
  | more (st : ChunkSt) (total : Nat)
  /-- The body ended `used` bytes into the piece; the next request starts there. -/
  | done (used : Nat)
  /-- Malformed: 400, close. -/
  | bad
  /-- Longer than the limit: 413, close. -/
  | tooBig
  deriving Repr, DecidableEq, Inhabited

/-- The same verdict for a piece that follows `k` bytes already read: an end `used` bytes into
it is `k + used` bytes into both. -/
def BodyStep.after (k : Nat) : BodyStep → BodyStep
  | .done used => .done (k + used)
  | v => v

/-- The verdict after a piece: over the limit (decoded bytes plus the rest of the chunk being
read), ended, malformed, or more to read. -/
def chunkVerdict (limit total : Nat) (st : ChunkSt) (used : Nat) : BodyStep :=
  if total + st.pending > limit then .tooBig
  else match st with
    | .done => .done used
    | .err => .bad
    | st => .more st total

/-- Feed one piece of a chunked body to decoder state `st`, with `total` body bytes decoded
before it, under the body limit `limit`: the verdict and the data bytes this piece decoded. The
shell starts with `chunkFeed limit .start 0 (bytes after the head)` and continues with each
piece it reads while the verdict is `.more`. -/
def chunkFeed (limit : Nat) (st : ChunkSt) (total : Nat) (piece : Bytes) : BodyStep × Bytes :=
  match st.feed piece with
  | (st', out, used) => (chunkVerdict limit (total + out.length) st' used, out)

/-! ## The encoding the decoder accepts (the grammar, as a function) -/

/-- The value of a run of hex digits. -/
def hexValue (ds : Bytes) : Nat := ds.foldl (fun a c => a * 16 + (hexVal? c).getD 0) 0

/-- A chunk as sent: its size digits, its extension (empty, or `BWS ";" …`), its data. -/
structure Chunk where
  size : Bytes
  ext : Bytes
  data : Bytes
  deriving Repr, DecidableEq

/-- A chunk on the wire: size, extension, CRLF, data, CRLF. -/
def Chunk.wire (c : Chunk) : Bytes := c.size ++ c.ext ++ crlf ++ c.data ++ crlf

/-- A trailer field line on the wire. -/
def trailerWire (f : Bytes × Bytes) : Bytes := f.1 ++ [58] ++ f.2 ++ crlf

/-- A chunked body on the wire: the chunks, the last chunk (`zeros` and its extension), the
trailer fields, the final CRLF. -/
def chunkedWire (cs : List Chunk) (zeros lastExt : Bytes) (tr : List (Bytes × Bytes)) : Bytes :=
  cs.flatMap Chunk.wire ++ zeros ++ lastExt ++ crlf ++ tr.flatMap trailerWire ++ crlf

/-- A chunk size as the grammar allows it here: 1 to `maxSizeDigits` hex digits. -/
def sizeDigitsOk (ds : Bytes) : Bool :=
  !ds.isEmpty && ds.length ≤ maxSizeDigits && ds.all (fun c => (hexVal? c).isSome)

/-- A chunk extension as the grammar allows it: empty, or `BWS ";" BWS name [BWS "=" BWS value]`
repeated, at most `maxExt` bytes. -/
def extOk (x : Bytes) : Bool :=
  x.isEmpty || (x.length ≤ maxExt && (match extRun .ws x with | some e => extEnd e | none => false))

/-- A well-formed chunk: valid size digits whose value is the length of its non-empty data, and a
valid extension. -/
def Chunk.ok (c : Chunk) : Bool :=
  sizeDigitsOk c.size && hexValue c.size == c.data.length && !c.data.isEmpty && extOk c.ext

/-- The bytes trailer fields count against `maxTrailer`: name, colon, value of each. -/
def trailerLen (tr : List (Bytes × Bytes)) : Nat := (tr.map fun f => f.1.length + 1 + f.2.length).sum

/-- Trailer fields as the grammar allows them: token names, field-byte values, at most
`maxTrailer` bytes. -/
def trailerOk (tr : List (Bytes × Bytes)) : Bool :=
  tr.all (fun f => isToken f.1 && validValue f.2) && trailerLen tr ≤ maxTrailer

/-- A well-formed chunked body: well-formed chunks, a last chunk of 1 to 16 zeros with a valid
extension, and well-formed trailer fields. -/
def chunkedOk (cs : List Chunk) (zeros lastExt : Bytes) (tr : List (Bytes × Bytes)) : Bool :=
  cs.all Chunk.ok && sizeDigitsOk zeros && hexValue zeros == 0 && extOk lastExt && trailerOk tr

end LeanNginx
