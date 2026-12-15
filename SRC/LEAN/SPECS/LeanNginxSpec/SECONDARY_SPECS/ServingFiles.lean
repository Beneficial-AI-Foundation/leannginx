import LeanNginxSpec.Vocabulary
/-!
# Secondary specs: ServingFiles

The requirements these primary specs are made of, each stated in full as a `def … : Prop`
with its requirement text (sentence, details, source). The statements are those of
`SRC/LEAN/PROOFS/LeanNginx/Requirements.lean`; the proof of each spec, under the same name in
`SRC/LEAN/PROOFS/LeanNginxProofs/SECONDARY_SPECS/ServingFiles.lean`, is that theorem, so Lean checks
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
**R9. With `root`, the file named by the URI is served, and no other.** A GET or HEAD for a
file path in a plain `root` location looks at exactly `root ++ $uri`: it serves that file if it
exists, redirects to `$uri/` if it is a directory, and answers 404 otherwise.
Source: nginx documentation, `root`.
-/
def R9_root_serves_named_file : Prop :=
  ∀ (h : HttpConf) (sv : Server) (req : Request) (v : Vars) (raw : Bytes) (np : NPath)
     (hn : normalizePath raw = some np) (o : Bytes → Option Kind) (l : Location)
     (hl : (selectLocation sv.locations np.uri).getD defaultLocation = l) (hsv : sv.ret = none)
     (hret : l.ret = none) (hpx : l.proxy = none) (htf : l.tryFiles = none) (hal : l.alias = none)
     (hm : req.method = b!"GET" ∨ req.method = b!"HEAD") (hd : np.dir = false),
    let root := dropTrailingSlash ((effective h sv l).root.getD defaultRoot)
    (route h sv req v np).run o =
      match o (root ++ np.uri) with
      | some (.file size mtime) => .file (root ++ np.uri) size mtime
      | some .dir => .redirect 301 (dirRedirect np req.query)
      | none => .error 404

/--SECONDARY SPEC
**R10. With `alias`, the location prefix is replaced, and nothing else.** For
`location /p/ { alias /dir/; }`, `location /p { alias /dir/; }` or `location /p { alias /dir; }`,
a GET or HEAD for `/p/x/y` looks at exactly `/dir/x/y`. As in nginx, the path is the alias
followed by the rest of the URI; where nginx would let that rest continue the alias's last name
(`location /p/ { alias /dir; }` with `/p/x/y` → `/dirx/y`, or `location /p { alias /dir; }` with
`/px/y` → `/dirx/y`, beside the alias's folder), leannginx looks at no file and answers 404
(`Spec.route_alias_leaves`), and `nginx -t` warns about such an alias (`aliasWarnings`).
Source: nginx documentation, `alias`.
-/
def R10_alias_replaces_prefix : Prop :=
  ∀ (h : HttpConf) (sv : Server) (req : Request) (v : Vars) (raw : Bytes) (np : NPath)
     (hn : normalizePath raw = some np) (o : Bytes → Option Kind) (l : Location)
     (hl : (selectLocation sv.locations np.uri).getD defaultLocation = l) (hsv : sv.ret = none)
     (hret : l.ret = none) (hpx : l.proxy = none) (htf : l.tryFiles = none) (a : Bytes)
     (hal : l.alias = some a) (hm : req.method = b!"GET" ∨ req.method = b!"HEAD")
     (hd : np.dir = false) (p rest : List Bytes) (hsegs : np.segs = p ++ rest) (hne : rest ≠ [])
     (hpre : l.uri = joinSegs p ∨ (l.uri = joinSegs p ++ [47] ∧ a.getLast? = some 47)),
    let file := dropTrailingSlash a ++ joinSegs rest
    (route h sv req v np).run o =
      match o file with
      | some (.file size mtime) => .file file size mtime
      | some .dir => .redirect 301 (dirRedirect np req.query)
      | none => .error 404

/--SECONDARY SPEC
**R12. `try_files $uri $uri/ …` serves the file the request names.** In a `root` location
whose `try_files` entries before the fallback are `$uri` or `$uri/`, the only file that can be
served is `root ++ $uri` of the request itself: the URI the location (and its access check) was
chosen on. A file is never served for a directory path.
Source: nginx documentation, `try_files`.
-/
def R12_try_files_uri : Prop :=
  ∀ (h : HttpConf) (sv : Server) (req : Request) (v : Vars) (raw : Bytes) (np : NPath)
     (hn : normalizePath raw = some np) (hv : v.uri = np.uri) (o : Bytes → Option Kind)
     (l : Location) (hl : (selectLocation sv.locations np.uri).getD defaultLocation = l)
     (hal : l.alias = none) (items : List Bytes) (last : Bytes)
     (htf : l.tryFiles = some (items ++ [last]))
     (hitems : ∀ i ∈ items, i = b!"$uri" ∨ i = b!"$uri/") (path : Bytes) (size : Nat)
     (mtime : Int) (hr : (route h sv req v np).run o = .file path size mtime),
    np.dir = false ∧ path = dropTrailingSlash ((effective h sv l).root.getD defaultRoot) ++ np.uri

/--SECONDARY SPEC
**R20. A file response never reads outside the file, and a 206 says what it carries.**
Whatever `Range`, `If-Range` and conditional headers the client sends, the byte range a file
response sends lies within the file, and its `Content-Length` is that range's length. A 206 sends
bytes `a` to `b` of the file (`a ≤ b < size`) and says so in `Content-Range: bytes a-b/size`,
unless it is a multipart answer: then it lists at least two parts, each inside the file, together
no longer than the file (nginx's limit) or `maxMultipart`, and the body is built from them (R50).
Source: RFC 9110 §14.4, §14.6, §15.3.7; CWE-125.
-/
def R20_ranges_in_file : Prop :=
  ∀ (req : Request) (mime : Bytes) (size : Nat) (mtime now : Int) (tag : Bytes),
    (∀ off len, (fileResponse req mime size mtime now tag).body = some (off, len) →
      off + len ≤ size ∧
        (b!"Content-Length", decDigits len) ∈ (fileResponse req mime size mtime now tag).headers) ∧
    ((fileResponse req mime size mtime now tag).status = 206 →
      (fileResponse req mime size mtime now tag).parts = [] →
      ∃ a b, a ≤ b ∧ b < size ∧ (fileResponse req mime size mtime now tag).body = some (a, b + 1 - a) ∧
        (b!"Content-Range",
            b!"bytes " ++ decDigits a ++ [45] ++ decDigits b ++ [47] ++ decDigits size) ∈
          (fileResponse req mime size mtime now tag).headers) ∧
    ((fileResponse req mime size mtime now tag).parts ≠ [] →
      (fileResponse req mime size mtime now tag).status = 206 ∧
      (fileResponse req mime size mtime now tag).body = none ∧
      (∀ p ∈ (fileResponse req mime size mtime now tag).parts, p.1 ≤ p.2 ∧ p.2 < size) ∧
      2 ≤ (fileResponse req mime size mtime now tag).parts.length ∧
      partsLen (fileResponse req mime size mtime now tag).parts ≤ size ∧
      partsLen (fileResponse req mime size mtime now tag).parts ≤ maxMultipart)

/--SECONDARY SPEC
**R44. A file range is sent as it is on disk, and a multipart answer is built from the
file's bytes.** `sendFileRange` (what the server runs for a file answer, with the offset and
length `filePlan` chose, R20) of a file whose bytes are `d`: everything it writes goes to the
connection; the bytes written are a prefix of bytes `off` to `off + len` of the file (cut at its
end); and when it returns, it has written exactly those bytes and returns their number. Nothing
else is written, whatever the reads return. `readFileRange` returns exactly those bytes and
writes nothing. For a multipart answer (`FilePlan.multipart`, R50) the server runs
`sendMultipart`: it reads each part's bytes (`readParts`, as `readFileRange` reads them) and
either writes exactly one response — `renderHead 206` of the `Server`/`Date` fields, the
`Content-Type: multipart/byteranges; boundary=…` and `Content-Length` fields `multipartAnswer`
built from the parts' bytes of `d`, the plan's fields and `Connection`, then (unless HEAD) the
body `multipartAnswer` built from them — or, when those bytes cannot be framed (they do not have
the parts' lengths: the file is shorter than its `stat` said), does what its fallback does (the
server's: the whole file, the request without `Range`; if that fails the same way, 500).
Trusted: that `Main`'s file handle reads the file's bytes in order (`IO.FS.Handle.read`), and that
the file does not change while it is sent.
Source: RFC 9110 §14.4 (the 206 carries the range's bytes), §14.6, §15.3.7.2, §6.4.
-/
def R44_file_bytes : Prop :=
  ∀ (S : Snap) (ch : Chan) (sc : Bytes) (sni : Option Bytes) (path : String) (off len : Nat)
     (d : ByteArray) (hd : S.files path = some d) (w : World),
    (∃ es, (run (Shell.sendFileRange (mops S) (mLink ch sc sni) path off len) w).2.tr = w.tr ++ es ∧
      (∀ e ∈ es, ∃ b, e = .send ch b) ∧ txData ch es <+: (d.data.toList.drop off).take len ∧
      ∀ n, (run (Shell.sendFileRange (mops S) (mLink ch sc sni) path off len) w).1 = .ok n →
        txData ch es = (d.data.toList.drop off).take len ∧ n = min len (d.size - off)) ∧
    Sat (Shell.readFileRange (mops S) path off len)
      (fun r es => es = [] ∧ ∃ x, r = .ok x ∧ x.data.toList = (d.data.toList.drop off).take len) ∧
    (∀ cx req base mime fsize hs ps sendBody whole (W : Except IO.Error Shell.Out → List Ev → Prop),
      Sat whole W →
      Sat (Shell.sendMultipart (mops S) cx (mLink ch sc sni) req path base mime fsize hs ps sendBody whole)
        (fun r es =>
          (∃ seed k fs body,
            multipartAnswer seed mime fsize ps
              (ps.map fun p => (d.data.toList.drop p.1).take (p.2 + 1 - p.1)) = some (k, fs, body) ∧
            es = [.send ch (Shell.bytesOf (renderHead 206 (base ++ fs ++ hs ++
              [connHeader (keepAfter cx.http.keepaliveTimeout req 206 true)]) ++
              (if sendBody then body else [])))]) ∨
          (∃ seed, multipartAnswer seed mime fsize ps
              (ps.map fun p => (d.data.toList.drop p.1).take (p.2 + 1 - p.1)) = none ∧ W r es))) ∧
    (∀ cx req p size mtime eff err,
      Shell.sendFile (mops S) cx (mLink ch sc sni) req p size mtime eff err =
        Shell.sendFileAs (mops S) cx (mLink ch sc sni) req req p size mtime eff err
          (Shell.sendFileAs (mops S) cx (mLink ch sc sni) req (Shell.noRange req) p size mtime eff err
            (Shell.sendErrorPage (mops S) cx (mLink ch sc sni) (req.method == b!"HEAD") 500)))

/--SECONDARY SPEC
**R50. Byte ranges as RFC 9110 §14 and nginx read them, several as `multipart/byteranges`.**
The range unit is compared without regard to case and whitespace around elements is skipped; a
range set that is invalid (`9-0`, `abc`, a number of more than 18 digits) is refused with 416
(§14.2 allows ignoring or rejecting it; nginx rejects it); an empty set or another unit is
ignored. `bytes=first-last` is exactly: 416 if invalid or `first` is past the end, else `first`
to `last` cut at the end. The satisfiable ranges of a set are answered in the order asked: one as
a single part, several as a multipart answer, unless together they are longer than the file
(nginx's limit) or than `maxMultipart` (then the whole file, §14.2 MAY ignore); every part lies
in the file. A multipart answer's body is, for each part, CRLF, `--boundary`, CRLF, the part's
`Content-Type` and `Content-Range`, an empty line and its bytes, then the close delimiter; the
boundary (nginx's 20-digit counter) occurs in no part (RFC 2046 §5.1.1); the head has
`Content-Type: multipart/byteranges; boundary=…` and a `Content-Length` equal to the body's length
and no `Content-Range` (§15.3.7.2). A HEAD gets the head a GET gets (R40c).
That the shell builds the body from the file's bytes of each part (and falls back to the whole
file when a part is read short because the file changed) is R44 (`sendMultipart`, over the model).
Source: RFC 9110 §14.1–§14.2, §14.6, §15.3.7.2; RFC 2046 §5.1.1; nginx `ngx_http_range_filter`.
-/
def R50_ranges_multipart : Prop :=
    (∀ size a b s e, parseNat? a = some s → parseNat? b = some e →
      resolveRange size (b!"bytes=" ++ a ++ 45 :: b) =
        if e < s ∨ size ≤ s then .unsat else .part s (min e (size - 1))) ∧
    (∀ size spec, (∀ a b, resolveRange size spec = .part a b → a ≤ b ∧ b < size) ∧
      (∀ qs, resolveRange size spec = .multi qs →
        (∀ p ∈ qs, p.1 ≤ p.2 ∧ p.2 < size) ∧ 2 ≤ qs.length ∧ partsLen qs ≤ size ∧
          partsLen qs ≤ maxMultipart)) ∧
    (∀ seed mime size ps datas k fs body,
      multipartAnswer seed mime size ps datas = some (k, fs, body) →
      datas.map List.length = ps.map (fun p => p.2 + 1 - p.1) ∧
      body = ((ps.zip datas).map fun x =>
          crlf ++ b!"--" ++ boundaryOf k ++ crlf ++ encapsulated mime size x.1 x.2).flatten ++
        crlf ++ b!"--" ++ boundaryOf k ++ b!"--" ++ crlf ∧
      (∀ x ∈ ps.zip datas, ¬ ∃ u w,
        encapsulated mime size x.1 x.2 = u ++ b!"--" ++ boundaryOf k ++ w) ∧
      fs = [(b!"Content-Type", b!"multipart/byteranges; boundary=" ++ boundaryOf k),
            (b!"Content-Length", decDigits body.length)]) ∧
    resolveRange 1000 b!"Bytes=0-1" = .part 0 1 ∧
    resolveRange 1000 b!"bytes= 0-1" = .part 0 1 ∧
    resolveRange 1000 b!"bytes=9-0" = .unsat ∧
    resolveRange 1000 b!"bytes=0-1, 5-6" = .multi [(0, 1), (5, 6)] ∧
    resolveRange 1000 b!"bytes=0-999,0-999" = .full

/--SECONDARY SPEC
**R58. An absolute `index` file is an internal redirect, like any other.** nginx: "The last
element of the list can be a file with an absolute path" and "using an index file causes an
internal redirect". For a directory request, the first `index` name that is a safe segment and
exists is served by an internal redirect to it; an absolute name reached in the list is an
internal redirect to that path with the request's query, without a `stat`; then a listing, 403
or 404. As in nginx (`ngx_http_index_test_dir`), a relative name that is missing makes the
directory itself be checked: when it is not a directory the answer is 404, also when a later
absolute name would have redirected. Routing starts again at the target, so every guarantee of internal redirects holds for it
(R14, R29: the target location's `allow`/`deny` and `auth_basic`, confinement under its root).
`nginx -t` accepts an absolute name only as the last of its directive and only when it normalises.
Source: nginx `ngx_http_index_module`; RFC 3986 §5.2.4.
-/
def R58_absolute_index : Prop :=
    (∀ (eff : Settings) (np : NPath) (base : Bytes) (segs idxs : List Bytes) (o : Bytes → Option Kind),
      (serveDir eff np base segs idxs).run o =
        if ((idxs.takeWhile (fun i => !(segOk i && statFile (o (base ++ joinSegs (segs ++ [i]))) ||
            i.head? == some 47))).any segOk && !statDir (o (base ++ joinSegs segs))) = true then .error 404
        else
        match idxs.find? (fun i => segOk i && statFile (o (base ++ joinSegs (segs ++ [i]))) ||
            i.head? == some 47) with
        | some i =>
          if i.head? == some 47 then
            (match normalizeDecoded i with
             | some np' => .internal np' none
             | none => .error 500)
          else .internal ⟨np.segs ++ [i], false⟩ none
        | none =>
          match o (base ++ joinSegs segs) with
          | some .dir => if eff.autoindex.getD false then .autoindex (base ++ joinSegs segs) else .error 403
          | _ => .error 404) ∧
    (∀ d : Directive, argsError d = none → literalDirectives.contains d.name = true →
      argRefs d.args = [] ∧ (d.name = b!"index" → (∀ a ∈ d.args.dropLast, a.head? ≠ some 47) ∧
        ∀ a ∈ d.args, a.head? = some 47 → (normalizeDecoded a).isSome = true))

/--SECONDARY SPEC
**R22, without the round trip.** A gzip encoding is chosen only when the client accepts gzip,
did not ask for a range, `gzip on` is in effect and the file is at most `gzipMaxSize` (1 MiB). A
client that lists `gzip;q=0` never gets gzip, whatever else it lists (`*` stands only for codings
not named). These are R22's second and third parts; R22's first part, the round trip of lean-zip's
encoder, is proved with `bv_decide` (it trusts Lean's compiled LRAT checker), so it is kept out of
the primary specs.
Source: RFC 9110 §8.4, §12.5.3; nginx `gzip`.
-/
def R22_gzip_choice : Prop :=
    (∀ eff req mime size, gzipApplies eff req mime size = true →
      acceptsGzip req.headers = true ∧ header? req.headers b!"range" = none ∧
        eff.gzip = some true ∧ size ≤ gzipMaxSize) ∧
    (∀ hs, ∀ i ∈ aeItems hs, i.1 = b!"gzip" → aeRefused i.2 = true → acceptsGzip hs = false)

end LeanNginxSpec
