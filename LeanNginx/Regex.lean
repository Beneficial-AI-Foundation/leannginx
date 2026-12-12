import LeanNginx.Bytes
/-!
# Regular expressions for `location ~` / `location ~*`

A matcher based on Brzozowski derivatives, over bytes, with a proof that it decides the
standard language semantics exactly (`matchB_iff` in `Proofs/Regex.lean`). It never backtracks.
`mkAlt` canonicalises every alternation it builds — flatten (associativity), sort (commutativity)
and de-duplicate (idempotence) — so the derivatives of a fixed pattern stay among finitely many
terms (Brzozowski's theorem, proved for this normal form: `derivs_mem_derivStates` in
`Proofs/RegexStates.lean`). The matcher's state after any input is one of the explicit list
`r.derivStates`, so its size is at most `r.stateBound`, a constant of the pattern, even for an
*ambiguous* operator-written regex such as `(a|aa)+b`: work per byte does not grow with input
length (no ReDoS blow-up). The constant can be exponential in the pattern's size.

Supported syntax (the PCRE subset nginx configurations use in practice): literals, `.`, classes
`[a-z0-9_]`, `[^…]` (range ends may be escapes, `[!-\]]`), POSIX classes `[[:alpha:]]` (ASCII),
`\d \w \s \D \W \S`, escapes, groups `(…)` and `(?:…)`, alternation `|`, quantifiers
`* + ? {n} {n,} {n,m}` (a lazy `?` suffix is accepted and does not change what is matched; a
possessive `*+`/`++` suffix is accepted but treated as greedy, so on a pattern like `a*+a` it can
accept where PCRE would not — operator-visible, not a soundness issue for matches), anchors `^`
at the start and `$` at the end of a top-level alternative. `$` is PCRE's: the end of the URI or
just before a final newline (`dollarRe`), so `/admin%0A` selects `location ~ ^/admin$` as in
nginx. `~*` is case-insensitive (ASCII). Captures `$1` … `$9` are computed by `RegexCap.lean`
(PCRE's first match, without backtracking; R68) for `return`, `try_files` and `proxy_pass`; in a
location that uses them a possessive quantifier is refused, and `alias` in a regex location is
not supported; back-references, look-around, unsupported escapes, `{n,m}` with `m < n`, `{,m}`,
ranges with a class at an end (`[\w-.]`) and unknown POSIX classes are rejected with an error,
and so is a pattern that compiles to more than `maxReSize` nodes.

What is proved about the translation (`SpecAuthRegex.lean`): anchors (`regex_anchors`),
top-level alternation (`regex_alternation`), literal patterns (`regex_literal*`), counted
repetition (`regex_bounded`, …), the classes (`regex_escape_classes`, `regex_posix_classes`),
case-insensitivity of `~*` (`regex_ci_lower`), refused escapes, the size cap, and a one-step
derivative size bound (`regex_deriv_size`), and that the matcher only ever holds one of an
explicit finite list of states per pattern (`regex_finite_states`), so the work per byte is
bounded by a constant of the pattern. Not proved: that every other construct means what PCRE
means (checked by vectors).
-/
namespace LeanNginx

/-- A set of bytes: a list of inclusive ranges, possibly negated. -/
structure CClass where
  neg : Bool
  ranges : List (UInt8 × UInt8)
  deriving Repr, DecidableEq, Inhabited

def CClass.mem (c : CClass) (x : UInt8) : Bool :=
  c.ranges.any (fun (a, b) => a ≤ x && x ≤ b) != c.neg

inductive Re where
  | none
  | eps
  | cls (c : CClass)
  | seq (a b : Re)
  | alt (a b : Re)
  | star (a : Re)
  deriving Repr, DecidableEq, Inhabited

/-- The language semantics: `Matches r s` says the whole of `s` is in the language of `r`. -/
inductive Matches : Re → Bytes → Prop where
  | eps : Matches .eps []
  | cls {c : CClass} {x : UInt8} : c.mem x = true → Matches (.cls c) [x]
  | seq {a b : Re} {s t : Bytes} : Matches a s → Matches b t → Matches (.seq a b) (s ++ t)
  | altL {a b : Re} {s : Bytes} : Matches a s → Matches (.alt a b) s
  | altR {a b : Re} {s : Bytes} : Matches b s → Matches (.alt a b) s
  | starNil {a : Re} : Matches (.star a) []
  | starCons {a : Re} {s t : Bytes} : Matches a s → Matches (.star a) t → Matches (.star a) (s ++ t)

def Re.nullable : Re → Bool
  | .none => false
  | .eps => true
  | .cls _ => false
  | .seq a b => a.nullable && b.nullable
  | .alt a b => a.nullable || b.nullable
  | .star _ => true

/-- `seq` with the obvious simplifications (keeps derivatives small). -/
def mkSeq : Re → Re → Re
  | .none, _ => .none
  | _, .none => .none
  | .eps, b => b
  | a, b => .seq a b

/-- The alternatives of a regex, flattening nested `alt`s: `a|b|c` -> `[a, b, c]`. -/
def Re.altList : Re → List Re
  | .alt a b => a.altList ++ b.altList
  | r => [r]

/-- Fold a list of alternatives back into a right-nested `alt` (`[]` -> `.none`). -/
def altOf : List Re → Re
  | [] => .none
  | [r] => r
  | r :: rs => .alt r (altOf rs)

/-- A structural key used only to order alternatives, so that `mkAlt` can sort them into a
canonical order. Any deterministic order works; this one is a prefix encoding of the tree. -/
def Re.key : Re → List Nat
  | .none => [0]
  | .eps => [1]
  | .cls c => 2 :: (if c.neg then 1 else 0) :: c.ranges.length :: c.ranges.flatMap (fun p => [p.1.toNat, p.2.toNat])
  | .seq a b => 3 :: (a.key ++ b.key)
  | .alt a b => 4 :: (a.key ++ b.key)
  | .star a => 5 :: a.key

/-- Lexicographic `≤` on `Nat` lists, as a `Bool` (the order `sortByKey` uses). -/
def natListLe : List Nat → List Nat → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => if a < b then true else if b < a then false else natListLe as bs

def Re.leB (a b : Re) : Bool := natListLe a.key b.key

/-- Insertion of `x` into `l` by `Re.leB` (structural, so `decide` reduces it in the kernel). -/
def insByKey (x : Re) : List Re → List Re
  | [] => [x]
  | y :: ys => if Re.leB x y then x :: y :: ys else y :: insByKey x ys

/-- Insertion sort of alternatives by `Re.leB`. -/
def sortByKey : List Re → List Re
  | [] => []
  | x :: xs => insByKey x (sortByKey xs)

/-- `alt` that normalises: `.none` is dropped, and the set of alternatives is flattened, sorted
and de-duplicated into a canonical form. Normalising (Brzozowski's A/C/I up to this order) bounds
the number of distinct derivatives, so the derivative matcher cannot blow up (no ReDoS), while the
language is unchanged (`mkAlt_iff`). -/
def mkAlt (a b : Re) : Re :=
  match a, b with
  | .none, b => b
  | a, .none => a
  | a, b => altOf ((sortByKey (a.altList ++ b.altList)).eraseDups)

/-- Brzozowski derivative: the words `w` such that `x :: w` matches `r`. -/
def Re.deriv (x : UInt8) : Re → Re
  | .none => .none
  | .eps => .none
  | .cls c => if c.mem x then .eps else .none
  | .seq a b =>
    if a.nullable then mkAlt (mkSeq (a.deriv x) b) (b.deriv x) else mkSeq (a.deriv x) b
  | .alt a b => mkAlt (a.deriv x) (b.deriv x)
  | .star a => mkSeq (a.deriv x) (.star a)

/-- Does `r` match the whole of `s`? -/
def Re.matchB (r : Re) : Bytes → Bool
  | [] => r.nullable
  | x :: s => (r.deriv x).matchB s

/-- The number of nodes of a regex. -/
def Re.size : Re → Nat
  | .none => 1
  | .eps => 1
  | .cls _ => 1
  | .seq a b => a.size + b.size + 1
  | .alt a b => a.size + b.size + 1
  | .star a => a.size + 1

/-- The largest compiled regex accepted (in `Re.size` nodes). Counted repetition multiplies the
size of what it repeats, so `((a{255}){255}){255}` would otherwise compile to 16 million nodes;
a bigger regex is a configuration error (`compileRegex_size`). Realistic `location` regexes are
a few hundred nodes. -/
def maxReSize : Nat := 10000

/-! ## Parsing -/

def rng (a b : UInt8) : UInt8 × UInt8 := (a, b)

def digitR : List (UInt8 × UInt8) := [rng 48 57]
def wordR : List (UInt8 × UInt8) := [rng 48 57, rng 65 90, rng 97 122, rng 95 95]
def spaceR : List (UInt8 × UInt8) := [rng 32 32, rng 9 13]

/-- Add the other ASCII case of every letter in the ranges. -/
def foldRanges (rs : List (UInt8 × UInt8)) : List (UInt8 × UInt8) :=
  rs ++ rs.flatMap fun (a, b) =>
    let up := if b < 65 || a > 90 then [] else [(max a 65 + 32, min b 90 + 32)]
    let lo := if b < 97 || a > 122 then [] else [(max a 97 - 32, min b 122 - 32)]
    up ++ lo

def mkCls (ci neg : Bool) (rs : List (UInt8 × UInt8)) : Re :=
  .cls { neg, ranges := if ci then foldRanges rs else rs }

/-- `.`: any byte except newline. -/
def dotRe : Re := .cls { neg := true, ranges := [rng 10 10] }
def anyByte : Re := .cls { neg := true, ranges := [] }

/-- `\d`-style escapes as ranges (`some (neg, ranges)`), else the literal byte. -/
def escRanges (c : UInt8) : Option (Bool × List (UInt8 × UInt8)) :=
  if c == 100 then some (false, digitR) else if c == 68 then some (true, digitR)
  else if c == 119 then some (false, wordR) else if c == 87 then some (true, wordR)
  else if c == 115 then some (false, spaceR) else if c == 83 then some (true, spaceR)
  else none

def escLiteral (c : UInt8) : UInt8 :=
  if c == 110 then 10 else if c == 116 then 9 else if c == 114 then 13 else c

/-- A letter or digit after `\` that PCRE gives a meaning we do not implement (`\b`, `\x2e`,
`\A`, `\z`, `\Q`, `\p{..}`, `\0`, …). Taking it as the plain letter would silently match
something else than nginx does, so it is a configuration error. `\n`, `\t`, `\r` and the class
escapes (`escRanges`) are supported; any other escaped byte is that byte. -/
def escUnsupported (c : UInt8) : Bool :=
  (isAlpha c || isDigit c) && !(c == 110 || c == 116 || c == 114)

/-- POSIX classes `[:name:]` (inside `[...]`), with their ASCII meaning in PCRE2 (no UCP). -/
def posixClass (name : Bytes) : Option (List (UInt8 × UInt8)) :=
  if name == b!"alpha" then some [rng 65 90, rng 97 122]
  else if name == b!"digit" then some digitR
  else if name == b!"alnum" then some [rng 48 57, rng 65 90, rng 97 122]
  else if name == b!"upper" then some [rng 65 90]
  else if name == b!"lower" then some [rng 97 122]
  else if name == b!"space" then some spaceR
  else if name == b!"blank" then some [rng 9 9, rng 32 32]
  else if name == b!"punct" then some [rng 33 47, rng 58 64, rng 91 96, rng 123 126]
  else if name == b!"xdigit" then some [rng 48 57, rng 65 70, rng 97 102]
  else if name == b!"word" then some wordR
  else if name == b!"cntrl" then some [rng 0 31, rng 127 127]
  else if name == b!"graph" then some [rng 33 126]
  else if name == b!"print" then some [rng 32 126]
  else if name == b!"ascii" then some [rng 0 127]
  else none

/-- One element of a `[...]` class: a single byte, or a set (`\d`, `[:alpha:]`). -/
inductive ClassItem where
  | byte (b : UInt8)
  | set (rs : List (UInt8 × UInt8))

/-- Read one class element. `[:name:]` must be a known POSIX class (a negated `[:^name:]`, an
unknown name or a missing `:]` is an error, where PCRE would sometimes read the `[` as a
literal); `[.` and `[=` (collating elements, which PCRE refuses too) are errors. -/
def classAtom : Bytes → Except String (ClassItem × Bytes)
  | [] => .error "regex: missing ]"
  | [92] => .error "regex: missing ]"
  | 92 :: c :: rest =>
    match escRanges c with
    | some (false, rs) => .ok (.set rs, rest)
    | some (true, _) => .error "regex: negated escapes inside [...] are not supported"
    | none =>
      if escUnsupported c then .error "regex: unsupported escape"
      else .ok (.byte (escLiteral c), rest)
  | 91 :: 58 :: rest =>
    match splitFirst 58 rest with
    | (name, some (93 :: r)) =>
      match posixClass name with
      | some rs => .ok (.set rs, r)
      | none => .error "regex: unknown POSIX class [:name:]"
    | _ => .error "regex: [: without :] inside [...]"
  | 91 :: 46 :: _ => .error "regex: POSIX collating elements [. .] are not supported"
  | 91 :: 61 :: _ => .error "regex: POSIX equivalence classes [= =] are not supported"
  | c :: rest => .ok (.byte c, rest)

/-- Body of `[...]` after `[` (and `^`): ranges and the rest after `]`. `first` is true for the
first element, where `]` is a literal (`[]a]`). A range runs between two single bytes, either of
which may be an escape (`[!-\]]`, `[\]-a]`, as in PCRE); a range with a set at either end
(`[a-\d]`, `[\w-.]`) is an error, as in PCRE2. A `-` first or last is literal. -/
def parseClassBody : Nat → Bool → Bytes → List (UInt8 × UInt8) →
    Except String (List (UInt8 × UInt8) × Bytes)
  | 0, _, _, _ => .error "regex: character class too long"
  | _, _, [], _ => .error "regex: missing ]"
  | fuel + 1, first, c :: s, acc =>
    if c == 93 && !first then .ok (acc, s) else
    match classAtom (c :: s) with
    | .error e => .error e
    | .ok (.byte a, 45 :: r') =>
      match r' with
      | [] => .error "regex: missing ]"
      | 93 :: _ => parseClassBody fuel false (45 :: r') (acc ++ [rng a a])
      | _ =>
        match classAtom r' with
        | .error e => .error e
        | .ok (.byte b, r'') =>
          if a ≤ b then parseClassBody fuel false r'' (acc ++ [rng a b])
          else .error "regex: invalid range in [...]"
        | .ok (.set _, _) => .error "regex: invalid range in [...]"
    | .ok (.byte a, r) => parseClassBody fuel false r (acc ++ [rng a a])
    | .ok (.set rs, 45 :: r') =>
      match r' with
      | 93 :: _ => parseClassBody fuel false (45 :: r') (acc ++ rs)
      | _ => .error "regex: invalid range in [...]"
    | .ok (.set rs, r) => parseClassBody fuel false r (acc ++ rs)

def digitsPrefix : Bytes → Bytes × Bytes
  | c :: rest => if isDigit c then let (d, r) := digitsPrefix rest; (c :: d, r) else ([], c :: rest)
  | [] => ([], [])

/-- `{n}`, `{n,}`, `{n,m}` after `{`: `.ok (some ((n, m?), rest))`; `.ok none` if it is not a
quantifier (then `{` is a literal, as in PCRE). Errors, as in PCRE: `{n,m}` with `m < n`, and a
count of more than 18 digits. `{,m}` is an error too: PCRE2 10.43 and later read it as `{0,m}`,
earlier versions as literal text, so its meaning depends on the nginx build. -/
def parseBraces (s : Bytes) : Except String (Option ((Nat × Option Nat) × Bytes)) :=
  let (d1, r1) := digitsPrefix s
  if d1.length > 18 then .error "regex: number too big in {} quantifier" else
  match parseNat? d1, r1 with
  | some n, 125 :: r => .ok (some ((n, some n), r))
  | some n, 44 :: 125 :: r => .ok (some ((n, none), r))
  | some n, 44 :: r2 =>
    let (d2, r3) := digitsPrefix r2
    if d2.length > 18 then .error "regex: number too big in {} quantifier" else
    match parseNat? d2, r3 with
    | some m, 125 :: r =>
      if n ≤ m then .ok (some ((n, some m), r)) else .error "regex: numbers out of order in {} quantifier"
    | _, _ => .ok none
  | none, 44 :: r2 =>
    match parseNat? (digitsPrefix r2).1, (digitsPrefix r2).2 with
    | some _, 125 :: _ => .error "regex: {,m} differs between PCRE versions; write {0,m}"
    | _, _ => .ok none
  | _, _ => .ok none

def repeatRe (a : Re) : Nat → Re
  | 0 => .eps
  | n + 1 => .seq a (repeatRe a n)

/-- `a{n,m}`: `n` copies, then up to `m - n` optional ones (nested). -/
def boundedRe (a : Re) (n : Nat) : Option Nat → Re
  | none => .seq (repeatRe a n) (.star a)
  | some m => .seq (repeatRe a n) (optRe (m - n))
where
  optRe : Nat → Re
    | 0 => .eps
    | k + 1 => .alt .eps (.seq a (optRe k))

/-- Apply a quantifier after an atom, if there is one. -/
def parseQuant (a : Re) : Bytes → Except String (Re × Bytes)
  | 42 :: rest => .ok (.star a, skipLazy rest)
  | 43 :: rest => .ok (.seq a (.star a), skipLazy rest)
  | 63 :: rest => .ok (.alt a .eps, skipLazy rest)
  | 123 :: rest =>
    match parseBraces rest with
    | .error e => .error e
    | .ok (some ((n, m), r)) =>
      if n > 255 || (m.getD n) > 255 then .error "regex: repetition count too large (max 255)"
      else if maxReSize < (m.getD n + 1) * (a.size + 3) then .error "regex: too large after repetition"
      else .ok (boundedRe a n m, skipLazy r)
    | .ok none => .ok (a, 123 :: rest)
  | s => .ok (a, s)
where
  skipLazy : Bytes → Bytes
    | 63 :: r => r
    | 43 :: r => r
    | r => r

mutual
/-- `alt := seq ('|' seq)*` -/
def parseAlt (ci : Bool) : Nat → Bytes → Except String (Re × Bytes)
  | 0, _ => .error "regex too complex"
  | fuel + 1, s => do
    let (a, r) ← parseSeq ci fuel s .eps
    match r with
    | 124 :: r' => let (b, r'') ← parseAlt ci fuel r'; pure (.alt a b, r'')
    | _ => pure (a, r)

/-- A sequence of quantified atoms, up to `|`, `)` or the end. -/
def parseSeq (ci : Bool) : Nat → Bytes → Re → Except String (Re × Bytes)
  | 0, _, _ => .error "regex too complex"
  | _, [], acc => pure (acc, [])
  | fuel + 1, c :: rest, acc =>
    if c == 124 || c == 41 then pure (acc, c :: rest) else do
    let (atom, r) ← parseAtom ci fuel (c :: rest)
    let (q, r) ← parseQuant atom r
    parseSeq ci fuel r (if acc == .eps then q else .seq acc q)

def parseAtom (ci : Bool) : Nat → Bytes → Except String (Re × Bytes)
  | 0, _ => .error "regex too complex"
  | _, [] => .error "regex: unexpected end"
  | fuel + 1, c :: rest =>
    if c == 40 then
      let body : Except String Bytes := match rest with
        | 63 :: 58 :: r => .ok r
        | 63 :: _ => .error "regex: (?...) groups other than (?:...) are not supported"
        | r => .ok r
      match body with
      | .error e => .error e
      | .ok r => do
        let (a, r') ← parseAlt ci fuel r
        match r' with
        | 41 :: r'' => pure (a, r'')
        | _ => throw "regex: missing )"
    else if c == 91 then
      let (neg, r) := match rest with
        | 94 :: r => (true, r)
        | r => (false, r)
      match parseClassBody 4096 true r [] with
      | .ok (rs, r') => pure (mkCls ci neg rs, r')
      | .error e => .error e
    else if c == 46 then pure (dotRe, rest)
    else if c == 92 then
      match rest with
      | [] => .error "regex: trailing backslash"
      | e :: r =>
        if isDigit e && e != 48 then .error "regex: back-references are not supported"
        else match escRanges e with
          | some (neg, rs) => pure (mkCls ci neg rs, r)
          | none =>
            if escUnsupported e then .error "regex: unsupported escape"
            else let l := escLiteral e; pure (mkCls ci false [rng l l], r)
    else if c == 94 || c == 36 then .error "regex: ^ and $ are only supported at the start and end"
    else if c == 42 || c == 43 || c == 63 then .error "regex: nothing to repeat"
    else pure (mkCls ci false [rng c c], rest)
end

/-- Split a pattern at its top-level `|`: those outside a group, a `[...]` class and an escape.
`classStart` is true right after `[` or `[^`, where a `]` is a literal (`[]a]`); `posix` is true
inside a `[:name:]` (or `[.x.]`, `[=x=]`) within a class, whose `]` does not end the class. -/
def splitTopAlts (p : Bytes) : List Bytes := go p 0 false false false [] []
where
  /-- `go rest depth inClass classStart posix cur done`: `cur` is the current alternative,
  reversed; `done` the finished ones, reversed. -/
  go : Bytes → Nat → Bool → Bool → Bool → Bytes → List Bytes → List Bytes
    | [], _, _, _, _, cur, done => (cur.reverse :: done).reverse
    | 93 :: rest, d, true, _, true, cur, done => go rest d true false false (93 :: cur) done
    | c :: rest, d, true, _, true, cur, done => go rest d true false true (c :: cur) done
    | 92 :: c :: rest, d, cls, _, _, cur, done => go rest d cls false false (c :: 92 :: cur) done
    | 91 :: 58 :: rest, d, true, _, _, cur, done => go rest d true false true (58 :: 91 :: cur) done
    | 91 :: 46 :: rest, d, true, _, _, cur, done => go rest d true false true (46 :: 91 :: cur) done
    | 91 :: 61 :: rest, d, true, _, _, cur, done => go rest d true false true (61 :: 91 :: cur) done
    | c :: rest, d, true, start, _, cur, done =>
      if c == 94 && start && cur.head? == some 91 then go rest d true true false (c :: cur) done
      else go rest d (start || c != 93) false false (c :: cur) done
    | 91 :: rest, d, false, _, _, cur, done => go rest d true true false (91 :: cur) done
    | 40 :: rest, d, false, _, _, cur, done => go rest (d + 1) false false false (40 :: cur) done
    | 41 :: rest, d, false, _, _, cur, done => go rest (d - 1) false false false (41 :: cur) done
    | 124 :: rest, 0, false, _, _, cur, done => go rest 0 false false false [] (cur.reverse :: done)
    | c :: rest, d, false, _, _, cur, done => go rest d false false false (c :: cur) done

/-- PCRE's `$` (without `DOLLAR_ENDONLY`, as nginx compiles it): the end of the subject, or just
before a newline that is its last byte. -/
def dollarRe : Re := .alt .eps (.cls { neg := false, ranges := [rng 10 10] })

/-- The pattern ends with a `$` that is not escaped (preceded by an even number of `\`). -/
def endsWithAnchor (p : Bytes) : Bool :=
  p.getLast? == some 36 && (p.dropLast.reverse.takeWhile (· == 92)).length % 2 == 0

/-- A top-level alternative starts with `^`. -/
def startAnchored (pat : Bytes) : Bool := pat.head? == some 94

/-- The alternative without a leading `^`. -/
def dropStart (pat : Bytes) : Bytes :=
  match pat with
  | 94 :: r => r
  | r => r

/-- A top-level alternative ends with an unescaped `$` (after its `^`, if any). -/
def endAnchored (pat : Bytes) : Bool := endsWithAnchor (dropStart pat)

/-- The body of a top-level alternative: without its `^` and `$` anchors. -/
def altBody (pat : Bytes) : Bytes :=
  if endAnchored pat then (dropStart pat).dropLast else dropStart pat

/-- One top-level alternative: a leading `^` and a trailing unescaped `$` anchor it; an
unanchored start or end matches anything, and `$` also matches before a final newline
(`dollarRe`). See `compileAlt_spec`. -/
def compileAlt (ci : Bool) (pat : Bytes) : Except String Re := do
  let p := altBody pat
  let (r, rest) ← parseAlt ci (4 * p.length + 4) p
  unless rest.isEmpty do throw "regex: unbalanced )"
  let r := if startAnchored pat then r else .seq (.star anyByte) r
  pure (if endAnchored pat then .seq r dollarRe else .seq r (.star anyByte))

/-- Bytes with a meaning in a regex: `\ ^ $ . | ? * + ( ) [ ] { }`. A pattern without them is a
literal (`compileRegex_literal`). -/
def isRegexMeta (c : UInt8) : Bool := b!"\\^$.|?*+()[]{}".contains c

/-- The alternatives, compiled one by one and joined with `alt`. -/
def compileAlts (ci : Bool) : List Bytes → Except String Re
  | [] => .ok .none
  | [a] => compileAlt ci a
  | a :: rest => do pure (Re.alt (← compileAlt ci a) (← compileAlts ci rest))

/-- Compile an nginx regex to a whole-URI matcher. Like PCRE, `^` and `$` belong to the
top-level alternative they are written in: `^/private|\.bak` matches a URI that starts with
`/private` *or* contains `.bak` anywhere (anchoring the whole alternation instead would make a
`deny` location silently miss `/x/file.bak`). A result of more than `maxReSize` nodes is an
error. -/
def compileRegex (ci : Bool) (pat : Bytes) : Except String Re := do
  let r ← compileAlts ci (splitTopAlts pat)
  if maxReSize < r.size then throw "regex: too large" else pure r

/-- Does the URI match the compiled location regex? -/
def regexMatches (r : Re) (uri : Bytes) : Bool := r.matchB uri

/-- The matcher's state after reading `w`: the derivative of `r` by the word `w`. `r.matchB w` is
`(r.derivs w).nullable` (`matchB_eq_derivs`). -/
def Re.derivs (r : Re) : Bytes → Re
  | [] => r
  | x :: w => (r.deriv x).derivs w

/-- `false` only if `r` matches no word at all (conservative: a class is assumed non-empty). Used
by `nginx -t` to rule out that a regex location can match below a given prefix. -/
def Re.maybeNonEmpty : Re → Bool
  | .none => false
  | .seq a b => a.maybeNonEmpty && b.maybeNonEmpty
  | .alt a b => a.maybeNonEmpty || b.maybeNonEmpty
  | _ => true

/-! ## Finitely many matcher states (for the specs)

The definitions below are not used to match: they name, for each regex, an explicit finite list
of terms, and `derivs_mem_derivStates` (`Proofs/RegexStates.lean`) proves that the matcher's
state after *any* input is one of them. This is Brzozowski's theorem for the normal form `mkAlt`
builds: without the de-duplication in `mkAlt` the list would not exist (the derivatives of
`(a|aa)*` grow without bound). The list is exponential in the size of the regex; it bounds the
work per byte by a constant of the pattern, it is never computed. -/

/-- All lists of at most `n` elements of `A`. -/
def wordsUpTo (A : List Re) : Nat → List (List Re)
  | 0 => [[]]
  | n + 1 => [] :: A.flatMap fun a => (wordsUpTo A n).map (a :: ·)

/-- Every alternation of at most `|A|` members of `A` (as `altOf` folds it). -/
def altsOver (A : List Re) : List Re := (wordsUpTo A A.length).map altOf

/-- The atoms (alternation-free terms that can occur as alternatives of a state) and the extra
states of a regex, by structural recursion: a state of `r` is `r` itself, an extra state, or an
alternation of atoms (`Re.derivStates`). -/
def Re.parts : Re → List Re × List Re
  | .none => ([.none], [])
  | .eps => ([.eps, .none], [])
  | .cls c => ([.cls c, .eps, .none], [])
  | .alt a b => (a.parts.1 ++ b.parts.1, a.parts.2 ++ b.parts.2)
  | .seq a b =>
    (.seq a b :: .none :: ((a.parts.2 ++ altsOver a.parts.1).map fun d => .seq d b) ++ b.parts.1,
     b :: b.parts.2)
  | .star a =>
    (.star a :: .none :: (a.parts.2 ++ altsOver a.parts.1).map fun d => .seq d (.star a), [])

/-- The states the matcher can reach from `r` after at least one byte. -/
def Re.later (r : Re) : List Re := r.parts.2 ++ altsOver r.parts.1

/-- Every state the matcher can be in while matching with `r`: `r` and `r.later`. -/
def Re.derivStates (r : Re) : List Re := r :: r.later

/-- The size of the largest state in `r.derivStates`: a per-pattern bound on the term the matcher
holds, whatever the input. -/
def Re.stateBound (r : Re) : Nat := (r.derivStates.map Re.size).foldr max 0

end LeanNginx
