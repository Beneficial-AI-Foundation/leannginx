import LeanNginx.Bytes
import LeanNginx.Http
import LeanNginx.Response
/-!
# Vocabulary of `LeanNginx.SpecCond`

Definitions the requirements and specs are stated in, moved unchanged from
`SRC/LEAN/PROOFS/LeanNginx/SpecCond.lean` (which imports this module and proves
their properties). Definitions only: SPECS imports CODE and nothing from PROOFS.
-/

namespace LeanNginx.Spec
open LeanNginx

/-- §13.2.2 steps 5 and 6. Step 5: a GET with `Range` and `If-Range` gets the range (or ranges,
§14.6) if `If-Range` holds and the range applies to the file, otherwise the whole file. Step 6: otherwise the method is
performed: the range if one applies, else the whole file. -/
def rfcStep5 (req : Request) (size : Nat) (tag : Bytes) (lm now : Int) : FileAnswer :=
  match rangeFor req size, header? req.headers b!"if-range" with
  | .part a b, some ir => if ifRangeHolds ir tag lm now then .part a b else .whole
  | .part a b, none => .part a b
  | .multi ps, some ir => if ifRangeHolds ir tag lm now then .multi ps else .whole
  | .multi ps, none => .multi ps
  | _, _ => .whole

/-- §13.2.2 step 4: for GET or HEAD without `If-None-Match`, a valid `If-Modified-Since` is
evaluated; it is false (the file was not modified after the date: `lm ≤ date`) → 304; otherwise
step 5. -/
def rfcStep4 (req : Request) (size : Nat) (tag : Bytes) (lm now : Int) : FileAnswer :=
  if (req.method == b!"GET" || req.method == b!"HEAD") &&
      (header? req.headers b!"if-none-match").isNone then
    match (header? req.headers b!"if-modified-since").bind parseHttpDate with
    | some d => if lm ≤ d then .notModified else rfcStep5 req size tag lm now
    | none => rfcStep5 req size tag lm now
  else rfcStep5 req size tag lm now

/-- §13.2.2 step 3: `If-None-Match` present: it is false when it is `*` or lists a tag weakly
matching the file's → 304 for GET and HEAD, 412 for other methods; true → step 5. Absent → step 4. -/
def rfcStep3 (req : Request) (size : Nat) (tag : Bytes) (lm now : Int) : FileAnswer :=
  match header? req.headers b!"if-none-match" with
  | some v =>
    if etagMatches v tag then
      (if req.method == b!"GET" || req.method == b!"HEAD" then .notModified else .failed)
    else rfcStep5 req size tag lm now
  | none => rfcStep4 req size tag lm now

/-- **RFC 9110 §13.2.2, the order of evaluation, for a file.** First §13.2.1: the answer without
preconditions would be 416 (an unsatisfiable range on a GET), so the preconditions are ignored.
Step 1: `If-Match` present: true → step 3, false → 412. Step 2: no `If-Match`, a valid
`If-Unmodified-Since`: true (`lm ≤ date`) → step 3, false → 412. An invalid date is ignored
(§13.1.4). Then step 3. -/
def rfcFileAnswer (req : Request) (size : Nat) (tag : Bytes) (lm now : Int) : FileAnswer :=
  if rangeFor req size = .unsat then .unsat else
  match header? req.headers b!"if-match" with
  | some v => if ifMatchHolds v (some tag) then rfcStep3 req size tag lm now else .failed
  | none =>
    match (header? req.headers b!"if-unmodified-since").bind parseHttpDate with
    | some d => if lm ≤ d then rfcStep3 req size tag lm now else .failed
    | none => rfcStep3 req size tag lm now

end LeanNginx.Spec
