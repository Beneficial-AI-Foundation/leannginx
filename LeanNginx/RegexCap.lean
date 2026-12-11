import LeanNginx.Regex
/-!
# Regex captures (`$1` … `$9`)

nginx sets `$1` … `$9` from the location regex that selected the request (PCRE: the leftmost
match, and among the matches that start there the first one in PCRE's backtracking order). This
file computes them without backtracking.

* `parseAltT` is the location parser of `Regex.lean` again, but it keeps the groups (`TRe.group`),
  the laziness of quantifiers (`*?`, `+?`, `??`, `{n,m}?`) and which branch an alternation tries
  first. It erases to exactly the `Re` that `parseAlt` builds (`Proofs/RegexCapParse.lean`), so
  the capture program matches exactly what the location's regex matches.
* `TRe.parses` is PCRE's backtracking order written as a list: every way a term can match a
  prefix of the input, first choice first (`a|b`: the ways of `a`, then those of `b`; `a*`
  greedy: one more iteration before stopping, lazy: the other way round; an iteration of a
  repeated group that matches the empty string ends the repetition, PCRE2's rule for groups that
  can match empty). `pcreMatches` lists the matches of a pattern in nginx's search order: start
  positions from left to right, top-level alternatives in order (`^` ones only at the start),
  ways in backtracking order, an end anchor `$` checked at the end. nginx takes the first. This
  is the specification; it backtracks and is never run.
* `capMatch` runs a list of threads (`CapTh`) in priority order over the input, one byte at a
  time. A thread is a byte class it waits for and the stack of what is left to match after it
  (`Item`). Before each byte, a thread whose key (its class and the shape of its stack) an
  earlier thread already has is dropped: both would match the same rest of the input, and the
  earlier one comes first. So the list never holds two threads with the same key, and every key
  is one of `leafConts` of the program: at most `(leafConts P.prog []).length + 1` threads,
  whatever the input (`capMatch_threads_bound`).

Not supported (an error, so `nginx -t` refuses a location that uses captures with them):
possessive quantifiers (`*+`, `++`, `?+`, `{n,m}+`), an empty group `()`, and everything
`compileRegex` refuses (named groups `(?<name>…)`, back-references, look-around, …).
-/
namespace LeanNginx

/-- A regex that keeps what captures need: groups, the greedy/lazy mode of `*`, and which side
of an alternation is tried first (`sw`: the right one). -/
inductive TRe where
  | none
  | eps
  | cls (c : CClass)
  | seq (a b : TRe)
  | alt (a b : TRe) (sw : Bool)
  | star (a : TRe) (greedy : Bool)
  | group (i : Nat) (a : TRe)
  deriving Repr, DecidableEq, Inhabited

/-- The regex without what only captures need. -/
def TRe.erase : TRe → Re
  | .none => .none
  | .eps => .eps
  | .cls c => .cls c
  | .seq a b => .seq a.erase b.erase
  | .alt a b _ => .alt a.erase b.erase
  | .star a _ => .star a.erase
  | .group _ a => a.erase

/-- A `Re` as a `TRe` (no groups, greedy, left alternative first). -/
def TRe.ofRe : Re → TRe
  | .none => .none
  | .eps => .eps
  | .cls c => .cls c
  | .seq a b => .seq (TRe.ofRe a) (TRe.ofRe b)
  | .alt a b => .alt (TRe.ofRe a) (TRe.ofRe b) false
  | .star a => .star (TRe.ofRe a) true

/-! ## Parsing (the location parser, keeping groups and laziness) -/

def repeatT (a : TRe) : Nat → TRe
  | 0 => .eps
  | n + 1 => .seq a (repeatT a n)

/-- `a{n,m}` (greedy `g`, else lazy): `n` copies, then up to `m - n` optional ones. -/
def boundedT (a : TRe) (n : Nat) (g : Bool) : Option Nat → TRe
  | none => .seq (repeatT a n) (.star a g)
  | some m => .seq (repeatT a n) (optT (m - n))
where
  optT : Nat → TRe
    | 0 => .eps
    | k + 1 => .alt .eps (.seq a (optT k)) g

/-- After a quantifier: `?` makes it lazy, `+` possessive (not supported). `(greedy, rest)`. -/
def quantMode : Bytes → Except String (Bool × Bytes)
  | 63 :: r => .ok (false, r)
  | 43 :: _ => .error "regex: possessive quantifiers (*+, ++, ?+, {n,m}+) are not supported with captures"
  | r => .ok (true, r)

/-- `parseQuant`, keeping laziness. -/
def parseQuantT (a : TRe) : Bytes → Except String (TRe × Bytes)
  | 42 :: rest =>
    match quantMode rest with
    | .ok (g, r) => .ok (.star a g, r)
    | .error e => .error e
  | 43 :: rest =>
    match quantMode rest with
    | .ok (g, r) => .ok (.seq a (.star a g), r)
    | .error e => .error e
  | 63 :: rest =>
    match quantMode rest with
    | .ok (g, r) => .ok (.alt a .eps (!g), r)
    | .error e => .error e
  | 123 :: rest =>
    match parseBraces rest with
    | .error e => .error e
    | .ok (some ((n, m), r)) =>
      if n > 255 || (m.getD n) > 255 then .error "regex: repetition count too large (max 255)"
      else if maxReSize < (m.getD n + 1) * (a.erase.size + 3) then .error "regex: too large after repetition"
      else
        match quantMode r with
        | .ok (g, r') => .ok (boundedT a n g m, r')
        | .error e => .error e
    | .ok none => .ok (a, 123 :: rest)
  | s => .ok (a, s)

/-- After `(`: the group's body and whether it captures (`(?:` does not; other `(?` forms are
not supported, as in `parseAtom`). -/
def groupKind : Bytes → Except String (Bytes × Bool)
  | 63 :: 58 :: r => .ok (r, false)
  | 63 :: _ => .error "regex: (?...) groups other than (?:...) are not supported"
  | r => .ok (r, true)

mutual
/-- `parseAlt`, keeping groups; `n` is the number of the next group. -/
def parseAltT (ci : Bool) : Nat → Bytes → Nat → Except String (TRe × Bytes × Nat)
  | 0, _, _ => .error "regex too complex"
  | fuel + 1, s, n =>
    match parseSeqT ci fuel s .eps n with
    | .error e => .error e
    | .ok (a, r, n1) =>
      match r with
      | 124 :: r' =>
        match parseAltT ci fuel r' n1 with
        | .error e => .error e
        | .ok (b, r'', n2) => .ok (.alt a b false, r'', n2)
      | _ => .ok (a, r, n1)

/-- `parseSeq`, keeping groups. -/
def parseSeqT (ci : Bool) : Nat → Bytes → TRe → Nat → Except String (TRe × Bytes × Nat)
  | 0, _, _, _ => .error "regex too complex"
  | _, [], acc, n => .ok (acc, [], n)
  | fuel + 1, c :: rest, acc, n =>
    if c == 124 || c == 41 then .ok (acc, c :: rest, n) else
    match parseAtomT ci fuel (c :: rest) n with
    | .error e => .error e
    | .ok (atom, r, n1) =>
      match parseQuantT atom r with
      | .error e => .error e
      | .ok (q, r') => parseSeqT ci fuel r' (if acc.erase == .eps then q else .seq acc q) n1

/-- `parseAtom`, keeping groups: a capturing group `(…)` gets the number `n` (groups are
numbered by their `(` from the left, as in PCRE); every other atom is `parseAtom`'s. -/
def parseAtomT (ci : Bool) : Nat → Bytes → Nat → Except String (TRe × Bytes × Nat)
  | 0, _, _ => .error "regex too complex"
  | _, [], _ => .error "regex: unexpected end"
  | fuel + 1, c :: rest, n =>
    if c == 40 then
      match groupKind rest with
      | .error e => .error e
      | .ok (r, cap) =>
        match parseAltT ci fuel r (if cap then n + 1 else n) with
        | .error e => .error e
        | .ok (a, r', n1) =>
          match r' with
          | 41 :: r'' =>
            if cap then
              if a.erase == .eps then .error "regex: an empty group () is not supported with captures"
              else .ok (.group n a, r'', n1)
            else .ok (a, r'', n1)
          | _ => .error "regex: missing )"
    else
      match parseAtom ci (fuel + 1) (c :: rest) with
      | .ok (r, rest') => .ok (TRe.ofRe r, rest', n)
      | .error e => .error e
end

/-- One top-level alternative: its anchors (`^`, `$`) and its body. -/
structure CapAlt where
  anch : Bool
  dollar : Bool
  body : TRe
  deriving Repr, DecidableEq, Inhabited

/-- A location regex for captures: its top-level alternatives, and the number of groups. -/
structure CapProg where
  alts : List CapAlt
  ngroups : Nat
  deriving Repr, DecidableEq, Inhabited

/-- `compileAlt` for captures: groups from number `n` on. -/
def compileCapAlt (ci : Bool) (pat : Bytes) (n : Nat) : Except String (CapAlt × Nat) :=
  let p := altBody pat
  match parseAltT ci (4 * p.length + 4) p n with
  | .error e => .error e
  | .ok (t, rest, n1) =>
    if rest.isEmpty then .ok ({ anch := startAnchored pat, dollar := endAnchored pat, body := t }, n1)
    else .error "regex: unbalanced )"

def compileCapAlts (ci : Bool) : List Bytes → Nat → Except String (List CapAlt × Nat)
  | [], n => .ok ([], n)
  | q :: qs, n =>
    match compileCapAlt ci q n with
    | .error e => .error e
    | .ok (a, n1) =>
      match compileCapAlts ci qs n1 with
      | .error e => .error e
      | .ok (as, n2) => .ok (a :: as, n2)

/-- The capture program of a location regex (`ci`: `~*`). Groups are numbered from 1 across the
whole pattern; group 0 is the whole match. -/
def compileCap (ci : Bool) (pat : Bytes) : Except String CapProg :=
  match compileCapAlts ci (splitTopAlts pat) 1 with
  | .error e => .error e
  | .ok (alts, n) => .ok { alts, ngroups := n - 1 }

/-! ## PCRE's order of matches (the specification) -/

/-- Capture positions by group number: `some (start, end)` for a group that took part. -/
abbrev Caps := List (Option (Nat × Nat))

def capPut (c : Caps) (i a b : Nat) : Caps := c.set i (some (a, b))

/-- Every way `t` matches a prefix of `s` (which starts at position `p` of the subject), in
PCRE's backtracking order: the captures, the position after the match and the rest of the
input. -/
def TRe.parses : TRe → Caps → Nat → Bytes → List (Caps × Nat × Bytes)
  | .none, _, _, _ => []
  | .eps, c, p, s => [(c, p, s)]
  | .cls k, c, p, s =>
    match s with
    | x :: s' => if k.mem x then [(c, p + 1, s')] else []
    | [] => []
  | .seq a b, c, p, s => (a.parses c p s).flatMap fun e => b.parses e.1 e.2.1 e.2.2
  | .alt a b sw, c, p, s => if sw then b.parses c p s ++ a.parses c p s else a.parses c p s ++ b.parses c p s
  | .group i a, c, p, s => (a.parses c p s).map fun e => (capPut e.1 i p e.2.1, e.2.1, e.2.2)
  | .star a g, c, p, s =>
    let more := (a.parses c p s).flatMap fun e =>
      if _h : e.2.2.length < s.length then (TRe.star a g).parses e.1 e.2.1 e.2.2 else [e]
    if g then more ++ [(c, p, s)] else (c, p, s) :: more
termination_by t _ _ s => (sizeOf t, s.length)
decreasing_by
  all_goals first
    | (apply Prod.Lex.right; assumption)
    | (apply Prod.Lex.left; simp only [TRe.seq.sizeOf_spec, TRe.alt.sizeOf_spec, TRe.group.sizeOf_spec,
        TRe.star.sizeOf_spec]; omega)

/-- No group has matched yet. -/
def capsInit (P : CapProg) : Caps := List.replicate (P.ngroups + 1) none

/-- PCRE's `$` (no `DOLLAR_ENDONLY`): the end, or just before a final newline. -/
def endOk (dollar : Bool) (rest : Bytes) : Bool := !dollar || rest.isEmpty || rest == [10]

/-- The matches that start at position `i` of `w`, in PCRE's order: the top-level alternatives
in order (one with `^` only at position 0), each one's ways in backtracking order, kept when the
end anchor holds. Group 0 is the match. -/
def pcreAt (P : CapProg) (w : Bytes) (i : Nat) : List Caps :=
  (P.alts.filter (fun a => i == 0 || !a.anch)).flatMap fun a =>
    ((TRe.group 0 a.body).parses (capsInit P) i (w.drop i)).flatMap fun e =>
      if endOk a.dollar e.2.2 then [e.1] else []

/-- All matches of `P` in `w` in PCRE's search order: leftmost start first. nginx's captures are
those of the first (`pcreFirst`). -/
def pcreMatches (P : CapProg) (w : Bytes) : List Caps :=
  (List.range (w.length + 1)).flatMap (pcreAt P w)

def pcreFirst (P : CapProg) (w : Bytes) : Option Caps := (pcreMatches P w).head?

/-! ## The program the threads run -/

def anyT : TRe := .cls { neg := true, ranges := [] }
def dollarT : TRe := .alt .eps (.cls { neg := false, ranges := [rng 10 10] }) false

/-- One alternative over the whole subject from its start: group 0 around the body, then `$`
or anything. -/
def CapAlt.prog (a : CapAlt) : TRe :=
  .seq (.group 0 a.body) (if a.dollar then dollarT else .star anyT true)

def altsT : List TRe → TRe
  | [] => .none
  | t :: ts => .alt t (altsT ts) false

/-- The whole search as one term: every alternative at position 0, else one byte and a lazy
`.*?` (the start moves right one byte at a time) before the alternatives without `^`. -/
def CapProg.prog (P : CapProg) : TRe :=
  .alt (altsT (P.alts.map CapAlt.prog))
    (.seq anyT (.seq (.star anyT false) (altsT ((P.alts.filter (fun a => !a.anch)).map CapAlt.prog)))) false

/-! ## Threads -/

/-- What is left to match after a byte: a term, or the end of group `i` opened at `p`. -/
inductive Item where
  | re (t : TRe)
  | close (i p : Nat)
  deriving Repr, Inhabited

/-- An item without its position: what decides how the rest of the input can match. -/
inductive CapShape where
  | re (t : TRe)
  | close (i : Nat)
  deriving Repr, DecidableEq, Inhabited

def Item.shape : Item → CapShape
  | .re t => .re t
  | .close i _ => .close i

/-- A thread waiting for a byte of class `x` with stack `st`, or a finished match. -/
inductive CapTh where
  | wait (x : CClass) (st : List Item) (c : Caps)
  | fin (c : Caps)
  deriving Repr, Inhabited

/-- A thread with `it` pushed under its stack. -/
def CapTh.push (it : Item) : CapTh → CapTh
  | .wait x st c => .wait x (st ++ [it]) c
  | .fin c => .fin c

/-- A thread of the body of group `i` opened at `p`: the group closes after it. -/
def CapTh.closeAt (i p : Nat) : CapTh → CapTh
  | .wait x st c => .wait x (st ++ [.close i p]) c
  | .fin c => .fin (capPut c i p p)

/-- The threads of `t` at position `p` up to their next byte, in priority order (`fin`: `t` is
done without reading a byte). -/
def expT : TRe → Caps → Nat → List CapTh
  | .none, _, _ => []
  | .eps, c, _ => [.fin c]
  | .cls x, c, _ => [.wait x [] c]
  | .seq a b, c, p => (expT a c p).flatMap fun
      | .wait x st c' => [.wait x (st ++ [.re b]) c']
      | .fin c' => expT b c' p
  | .alt a b sw, c, p => if sw then expT b c p ++ expT a c p else expT a c p ++ expT b c p
  | .star a g, c, p =>
    let it := (expT a c p).map (CapTh.push (.re (.star a g)))
    if g then it ++ [.fin c] else .fin c :: it
  | .group i a, c, p => (expT a c p).map (CapTh.closeAt i p)

/-- The threads of a stack at position `p`. -/
def expS : List Item → Caps → Nat → List CapTh
  | [], c, _ => [.fin c]
  | .re t :: k, c, p => (expT t c p).flatMap fun
      | .wait x st c' => [.wait x (st ++ k) c']
      | .fin c' => expS k c' p
  | .close i q :: k, c, p => expS k (capPut c i q p) p

/-- A thread's key: two threads with the same key match the same rest of the input. -/
def CapTh.key : CapTh → Option (CClass × List CapShape)
  | .wait x st _ => some (x, st.map Item.shape)
  | .fin _ => none

/-- Keep the first thread of each key. -/
def dedupeGo : List (Option (CClass × List CapShape)) → List CapTh → List CapTh
  | _, [] => []
  | seen, e :: es => if e.key ∈ seen then dedupeGo seen es else e :: dedupeGo (e.key :: seen) es

def dedupe (es : List CapTh) : List CapTh := dedupeGo [] es

/-- One byte `b` at position `p`: the threads waiting for it go on, the rest end. -/
def stepEv (b : UInt8) (p : Nat) : CapTh → List CapTh
  | .wait x st c => if x.mem b then expS st c (p + 1) else []
  | .fin _ => []

def CapTh.finCaps : CapTh → Option Caps
  | .fin c => some c
  | .wait _ _ _ => none

def vmRun : List CapTh → Nat → Bytes → Option Caps
  | es, _, [] => es.findSome? CapTh.finCaps
  | es, p, b :: s => vmRun (dedupe (es.flatMap (stepEv b p))) (p + 1) s

/-- The captures of the first match of `P` in `w` (`none`: no match), without backtracking. -/
def capMatch (P : CapProg) (w : Bytes) : Option Caps :=
  vmRun (dedupe (expS [.re P.prog] (capsInit P) 0)) 0 w

/-- The captured texts of `w` by group number (an unset group is empty, as in nginx). -/
def capTexts (w : Bytes) (c : Caps) : List Bytes :=
  c.map fun o => match o with
    | some (a, b) => (w.drop a).take (b - a)
    | none => []

/-! ## The finitely many thread keys (for the specs) -/

/-- The threads after reading all of `s` from position `p` (what `vmRun` holds at its end). -/
def vmTrace : List CapTh → Nat → Bytes → List CapTh
  | es, _, [] => es
  | es, p, b :: s => vmTrace (dedupe (es.flatMap (stepEv b p))) (p + 1) s

/-- The threads `capMatch P` holds after reading `u`. -/
def capState (P : CapProg) (u : Bytes) : List CapTh :=
  vmTrace (dedupe (expS [.re P.prog] (capsInit P) 0)) 0 u

/-- The keys a thread can have: one per byte class of the term, with the stack that follows it
there. -/
def leafConts : TRe → List CapShape → List (CClass × List CapShape)
  | .none, _ => []
  | .eps, _ => []
  | .cls x, k => [(x, k)]
  | .seq a b, k => leafConts a (.re b :: k) ++ leafConts b k
  | .alt a b _, k => leafConts a k ++ leafConts b k
  | .star a g, k => leafConts a (.re (.star a g) :: k)
  | .group i a, k => leafConts a (.close i :: k)

end LeanNginx
