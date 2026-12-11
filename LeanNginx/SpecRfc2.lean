import LeanNginx.SpecRfc
/-!
# RFC MUSTs of the pure layer, second part

Rows of `docs/rfc-musts.csv` proved here: the dates the server writes are IMF-fixdates (RFC 9110
§5.6.7, grammar written out from the RFC, not from `httpDate`); a `Range` field of another unit is
ignored (§14.2); a proxied answer is never evaluated against the request's preconditions
(§13.2.1). The rows about the connection, the proxy's upstream connection and the files sent are
proved over the shell model (`SpecShellConn.lean`, R43–R45).
-/

namespace LeanNginx.Spec
open LeanNginx LeanNginx.Proofs

/-! ## RFC 9110 §5.6.7: IMF-fixdate -/

/-- `DIGIT` (RFC 5234): `0`–`9`. -/
def DigitB (c : UInt8) : Prop := 48 ≤ c.toNat ∧ c.toNat ≤ 57

/-- `n` digits. -/
def NDigits (n : Nat) (b : Bytes) : Prop := b.length = n ∧ ∀ c ∈ b, DigitB c

/-- `day-name` of RFC 9110 §5.6.7. -/
def imfDayNames : List Bytes := [b!"Mon", b!"Tue", b!"Wed", b!"Thu", b!"Fri", b!"Sat", b!"Sun"]

/-- `month` of RFC 9110 §5.6.7. -/
def imfMonths : List Bytes :=
  [b!"Jan", b!"Feb", b!"Mar", b!"Apr", b!"May", b!"Jun", b!"Jul", b!"Aug", b!"Sep", b!"Oct",
   b!"Nov", b!"Dec"]

/-- RFC 9110 §5.6.7:
`IMF-fixdate = day-name "," SP date1 SP time-of-day SP GMT`,
`date1 = day SP month SP year` (`day = 2DIGIT`, `year = 4DIGIT`),
`time-of-day = hour ":" minute ":" second` (each `2DIGIT`), `GMT = %s"GMT"`. -/
def ImfFixdate (b : Bytes) : Prop :=
  ∃ dn dd mo yy hh mi ss, dn ∈ imfDayNames ∧ NDigits 2 dd ∧ mo ∈ imfMonths ∧ NDigits 4 yy ∧
    NDigits 2 hh ∧ NDigits 2 mi ∧ NDigits 2 ss ∧
    b = dn ++ b!"," ++ [32] ++ dd ++ [32] ++ mo ++ [32] ++ yy ++ [32] ++ hh ++ b!":" ++ mi ++
      b!":" ++ ss ++ [32] ++ b!"GMT"

theorem digitB_of (q : Nat) (h : q < 10) : DigitB (48 + q).toUInt8 := by
  have := (by decide : ∀ q < 10, 48 ≤ ((48 + q).toUInt8).toNat ∧ ((48 + q).toUInt8).toNat ≤ 57)
  exact this q h

theorem pad2_digits (n : Nat) (h : n < 100) : NDigits 2 (pad2 n) := by
  rw [pad2_eq n h]
  refine ⟨rfl, fun c hc => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact digitB_of _ (by omega)
  · exact digitB_of _ (Nat.mod_lt _ (by decide))

theorem year_digits (y : Nat) (h1 : 1000 ≤ y) (h2 : y < 10000) : NDigits 4 (decDigits y) := by
  rw [decDigits_four y h1 h2]
  refine ⟨rfl, fun c hc => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl
  · exact digitB_of _ (by omega)
  · exact digitB_of _ (Nat.mod_lt _ (by decide))
  · exact digitB_of _ (Nat.mod_lt _ (by decide))
  · exact digitB_of _ (Nat.mod_lt _ (by decide))

theorem dayNames_imf : ∀ i, i < 7 → dayNames.getD i [] ∈ imfDayNames := by decide

theorem monthNames_imf : ∀ i, i < 12 → monthNames.getD i [] ∈ imfMonths := by decide

/-- **Dates are written as IMF-fixdates** (RFC 9110 §5.6.7: "MUST generate those timestamps in
the IMF-fixdate format"; "MUST NOT generate additional whitespace"). For every second from 1970
to the end of year 9999, `httpDate` (the `Date`, `Last-Modified` and `Expires`-style values the
server writes) is an `ImfFixdate`: the grammar's pieces with exactly its single spaces. -/
theorem httpDate_imf (t : Int) (h0 : 0 ≤ t) (h1 : t < 253402300800) : ImfFixdate (httpDate t) := by
  have hs : t.toNat < 253402300800 := by omega
  have hc := civil_bounds (t.toNat / 86400) (by omega)
  obtain ⟨y, m, d, hciv⟩ : ∃ y m d, civil (t.toNat / 86400) = (y, m, d) := ⟨_, _, _, rfl⟩
  rw [hciv] at hc
  simp only at hc
  have e : httpDate t = dayNames.getD ((t.toNat / 86400 + 4) % 7) [] ++ b!"," ++ [32] ++ pad2 d ++
      [32] ++ monthNames.getD (m - 1) [] ++ [32] ++ decDigits y ++ [32] ++
      pad2 (t.toNat % 86400 / 3600) ++ b!":" ++ pad2 (t.toNat % 86400 % 3600 / 60) ++ b!":" ++
      pad2 (t.toNat % 86400 % 60) ++ [32] ++ b!"GMT" := by
    unfold httpDate
    simp only []
    rw [hciv]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  rw [e]
  exact ⟨_, _, _, _, _, _, _, dayNames_imf _ (Nat.mod_lt _ (by decide)),
    pad2_digits _ (by omega), monthNames_imf _ (by omega),
    year_digits _ (by omega) (by omega), pad2_digits _ (by omega), pad2_digits _ (by omega),
    pad2_digits _ (by omega), rfl⟩

/-! ## RFC 9110 §14.2: a range unit it does not understand -/

/-- **A `Range` of another unit is ignored** (RFC 9110 §14.2: "MUST ignore a Range header field
that contains a range unit it does not understand"; §14.1: range units are compared without regard
to case). The range unit is what comes before the first `=`; unless it is `bytes` in some case
(`lowerB`), or there is no `=` at all, the whole file is answered. -/
theorem resolveRange_other_unit (size : Nat) (spec : Bytes)
    (h : ∀ u r, spec = u ++ 61 :: r → 61 ∉ u → lowerB u ≠ b!"bytes") :
    resolveRange size spec = .full := by
  unfold resolveRange rangeSpecs
  rcases hs : splitFirst 61 spec with ⟨u, _ | r⟩
  · rfl
  · obtain ⟨he, hn⟩ := Proofs.splitFirst_some 61 spec u r hs
    have hu := h u r he hn
    simp only
    rw [if_neg (by simpa using hu)]

/-! ## RFC 9110 §13.2.1: a gateway does not evaluate preconditions -/

/-- **Proxied answers are not evaluated against preconditions** (RFC 9110 §13.2.1: a server that
cannot act as a cache "MUST NOT evaluate the conditional request header fields"; they are
forwarded): `condFinal`, which `answerRequest` applies to the answer, leaves a proxied answer as it
is, whatever the request's conditional fields. -/
theorem condFinal_proxy (h : HttpConf) (req : Request) (up : Upstream) (t m : Bytes) (fb : Bool)
    (adds sets : List (Bytes × Bytes)) (v : Vars) :
    condFinal h req (.proxy up t m fb adds sets v) = .proxy up t m fb adds sets v := rfl

end LeanNginx.Spec
