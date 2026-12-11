import LeanNginx.Response
/-!
# Multipart byte ranges (pure)

A 206 answer with several ranges carries them as the body parts of a `multipart/byteranges`
message (RFC 9110 §14.6, §15.3.7.2; RFC 2046 §5.1.1): each part is introduced by CRLF, `--`, the
boundary and CRLF, has its own `Content-Type` and `Content-Range` fields, an empty line and the
range's bytes; the body ends with CRLF, `--`, the boundary, `--` and CRLF. The head carries
`Content-Type: multipart/byteranges; boundary=…` and no `Content-Range` (§15.3.7.2).

The boundary is nginx's: a counter written as 20 decimal digits. Unlike nginx, the first counter
value whose delimiter does not occur in any part is taken (RFC 2046 §5.1.1: the boundary must not
appear inside the encapsulated parts), so the parts are read before the answer is built
(`maxMultipart` bounds them). Spec: `multipartAnswer_spec` (`SpecFeat.lean`).
-/
namespace LeanNginx

/-- Does `p` occur in `d` as consecutive bytes? -/
def occursIn (p : Bytes) : Bytes → Bool
  | [] => p.isEmpty
  | c :: cs => p.isPrefixOf (c :: cs) || occursIn p cs

/-- Boundary number `k`: its decimal digits, padded with zeros to 20 (nginx's `%0muA`). -/
def boundaryOf (k : Nat) : Bytes :=
  let d := decDigits k
  List.replicate (20 - d.length) 48 ++ d

/-- The header area of the body part for bytes `p.1` to `p.2` of a `size`-byte representation of
type `mime`: `Content-Type`, `Content-Range`, the empty line. -/
def partFields (mime : Bytes) (size : Nat) (p : Nat × Nat) : Bytes :=
  b!"Content-Type: " ++ cleanValue mime ++ crlf ++ b!"Content-Range: bytes " ++ decDigits p.1 ++
    [45] ++ decDigits p.2 ++ [47] ++ decDigits size ++ crlf ++ crlf

/-- A body part as it is encapsulated: its header area and its bytes. -/
def encapsulated (mime : Bytes) (size : Nat) (p : Nat × Nat) (d : Bytes) : Bytes :=
  partFields mime size p ++ d

/-- The delimiter of boundary `b` without its leading CRLF: `--` and the boundary. -/
def dashB (b : Bytes) : Bytes := b!"--" ++ b

/-- The multipart body: each part after CRLF and the delimiter line, then the close delimiter. -/
def multipartBody (b : Bytes) (encs : List Bytes) : Bytes :=
  encs.flatMap (fun e => crlf ++ dashB b ++ crlf ++ e) ++ crlf ++ dashB b ++ b!"--" ++ crlf

/-- The first boundary number from `k` on, trying at most `fuel`, whose delimiter occurs in none
of the encapsulated parts. -/
def pickBoundary (encs : List Bytes) : Nat → Nat → Option Nat
  | 0, _ => none
  | fuel + 1, k =>
    if encs.any (occursIn (dashB (boundaryOf k))) then pickBoundary encs fuel (k + 1) else some k

/-- The multipart answer for parts `ps` of a `size`-byte representation of type `mime`, whose
bytes were read as `datas`, trying boundary numbers from `seed`: the number used, the fields
`Content-Type` and `Content-Length`, and the body. `none` when a part read has not the part's
length (the file changed) or no boundary number is free among as many as the parts have bytes
plus one. -/
def multipartAnswer (seed : Nat) (mime : Bytes) (size : Nat) (ps : List (Nat × Nat))
    (datas : List Bytes) : Option (Nat × List (Bytes × Bytes) × Bytes) :=
  if datas.map List.length != ps.map (fun p => p.2 + 1 - p.1) then none else
  let encs := (ps.zip datas).map fun x => encapsulated mime size x.1 x.2
  match pickBoundary encs ((encs.map List.length).sum + 1) seed with
  | none => none
  | some k =>
    let body := multipartBody (boundaryOf k) encs
    some (k, [(b!"Content-Type", b!"multipart/byteranges; boundary=" ++ boundaryOf k),
              (b!"Content-Length", decDigits body.length)], body)

end LeanNginx
