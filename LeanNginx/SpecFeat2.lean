import LeanNginx.Proofs.Limit
import LeanNginx.Proofs.AuthCost
import LeanNginx.SpecServe
import LeanNginx.SpecAccess
import LeanNginx.SpecConfig
/-!
# Specs: `limit_req`, `limit_conn`, the order of the checks, and the cost of `auth_basic` (R55–R57, R60)

The statements are written from nginx's documentation of `ngx_http_limit_req_module` ("the
leaky bucket method … requests are processed at a defined rate … excessive requests are delayed
until their number exceeds the maximum burst size in which case the request is terminated with an
error"), `ngx_http_limit_conn_module` ("the number of connections per the defined key … only
connections with a request being processed are counted") and the phase order of the request
processing (`return` in the rewrite phase, `limit_req`/`limit_conn` in the pre-access phase,
`allow`/`deny` and `auth_basic` in the access phase); the cost model of the password check is an
operation count (SHA-256 compressions, user-file entries visited, encoding bytes compared).
-/

namespace LeanNginx.Spec
open LeanNginx LeanNginx.Proofs

/-! ## `limit_req`: the leaky bucket (R55) -/

/-- **The leaky-bucket bound, over every sequence of the shell's limiter calls.** From a fresh
limiter, in clock order, the requests of one client address that `limit_req` lets through in a
zone during any window `[t0, t1]` (ms) are at most `rate · (t1 − t0) + burst + 1`, `rate` being
the zone's rate (here in milli-requests per second, so the bound reads
`10^6 · count ≤ rate · (t1 − t0) + 10^6 · (burst + 1)`), whatever the other clients do. The `+ 1`
is the request that finds the bucket empty: nginx lets it through too (a window of length 0 with
`burst=0` admits one request). -/
theorem limit_req_window (seed : Nat) (rz : List ReqZone) (cz : List ConnZone) (j : Nat) (z : ReqZone)
    (hz : rz[j]? = some z) (evs : List LimEvent) (k : ClientAddr) (t0 t1 B : Nat)
    (hsort : List.Pairwise (fun a b => a.time ≤ b.time) evs)
    (hB : ∀ now a rg cg r, LimEvent.ask k now a rg cg ∈ evs → reqAskOf a.reqs z = some r → r.burst ≤ B) :
    1000000 * reqPassed rz cz z k t0 t1 (Limiter.init seed rz cz) evs ≤
      z.rate * (t1 - t0) + 1000000 * (B + 1) :=
  limRun_req_bound seed rz cz j z hz evs k t0 t1 B hsort hB

/-- A key without a state, in a list without a debt, is let through at level 0 whatever the
burst. -/
theorem reqTry_fresh_some (rate seed : Nat) (t : Table ReqNode) (k : ClientAddr) (now burst : Nat)
    (hn : t.eff seed k = none) :
    reqTry rate seed t k now burst =
      some (0, t.putEvict seed (reqStale rate now) (reqMerge rate now) k (reqNodeAfter now 0 none)) := by
  unfold reqTry
  simp only [hn, reqLevel, Nat.zero_le, ↓reduceIte]

/-- The bound is reached: with `burst=0`, a client without state, in a list without a debt, gets
its first request through (level 0), and a second one in the same millisecond is refused
(level 1000 > 0, nginx's `excess > burst`). -/
theorem limit_req_first_then_refused (rate seed : Nat) (t : Table ReqNode) (k : ClientAddr) (now : Nat)
    (hs : 0 < t.size) (hn : t.eff seed k = none) :
    ∃ t1, reqTry rate seed t k now 0 = some (0, t1) ∧ reqTry rate seed t1 k now 0 = none := by
  refine ⟨_, reqTry_fresh_some rate seed t k now 0 hn, ?_⟩
  have hself := putEvict_self t seed (reqStale rate now) (reqMerge rate now) k (reqNodeAfter now 0 none) hs
  unfold reqTry
  rw [eff_of_lookup _ _ _ _ hself]
  have hlev : reqLevel rate now (some (reqNodeAfter now 0 none)) = 1000 := by
    unfold reqLevel reqNodeAfter leak; simp
  simp only [hlev]
  rfl

/-- **nginx's bucket arithmetic** (`ngx_http_limit_req_lookup`) for a key with a state: a request
let through at `now` has level `e = excess − rate·ms/1000 + 1000` (at least 0; `ms` the time
since the state's `last`), `e ≤ burst · 1000`, and the key's state becomes `(e, now)` (nginx keeps
`last` when no millisecond passed). -/
theorem reqTry_spec (rate seed : Nat) (t : Table ReqNode) (k : ClientAddr) (now burst e : Nat)
    (t' : Table ReqNode) (hs : 0 < t.size) (h : reqTry rate seed t k now burst = some (e, t'))
    (n : ReqNode) (hn : t.lookup seed k = some n) :
    e = (n.excess + 1000) - rate * (now - n.last) / 1000 ∧ e ≤ burst * 1000 ∧
    t'.lookup seed k = some ⟨e, if now - n.last = 0 then n.last else now⟩ := by
  obtain ⟨he, hle, hput⟩ := reqTry_some rate seed t t' k now burst e h
  rw [eff_of_lookup _ _ _ _ hn] at he hput
  refine ⟨he, hle, ?_⟩
  rw [hput, putEvict_self _ _ _ _ _ _ hs]
  simp only [reqNodeAfter]

/-- A key without a state, in a list without a debt, starts at level 0 (nginx creates its node
with `excess = 0`): a request let through has `e = 0` and the key's state becomes `(0, now)`. -/
theorem reqTry_spec_fresh (rate seed : Nat) (t : Table ReqNode) (k : ClientAddr) (now burst e : Nat)
    (t' : Table ReqNode) (hs : 0 < t.size) (h : reqTry rate seed t k now burst = some (e, t'))
    (hn : t.eff seed k = none) :
    e = 0 ∧ t'.lookup seed k = some ⟨0, now⟩ := by
  obtain ⟨he, _, hput⟩ := reqTry_some rate seed t t' k now burst e h
  rw [hn] at he hput
  refine ⟨he, ?_⟩
  rw [hput, putEvict_self _ _ _ _ _ _ hs]
  simp only [reqNodeAfter, he, reqLevel]

/-- A request whose level (from its state, else its list's debt) is above `burst · 1000` is
refused (and `limitDecide` keeps every zone: `limitDecide_refused_keeps`). -/
theorem reqTry_over_burst (rate seed : Nat) (t : Table ReqNode) (k : ClientAddr) (now burst : Nat)
    (h : burst * 1000 < reqLevel rate now (t.eff seed k)) : reqTry rate seed t k now burst = none := by
  unfold reqTry; simp only; rw [if_neg (by omega)]

/-- **`limit_req` refuses only for the rate (LRU eviction, R69).** A request is refused exactly
when its level is above `burst · 1000`; never because its list is full: then the list evicts. -/
theorem reqTry_none_iff (rate seed : Nat) (t : Table ReqNode) (k : ClientAddr) (now burst : Nat) :
    reqTry rate seed t k now burst = none ↔ burst * 1000 < reqLevel rate now (t.eff seed k) := by
  unfold reqTry
  simp only
  split
  · rename_i h; simp only [reduceCtorEq, false_iff]; omega
  · rename_i h; simp only [true_iff]; omega

/-- **What a full list evicts (R69).** When a request of a key with no state is let through and
its list has no place (no free place and no stale state: `put` fails), the list's least recently
written pair `e` (the last: every put places its key first, `putEvict_head`) is evicted, the key
takes the first place, and the list's debt becomes `reqMerge`: the larger of what is left at
`now` of `e`'s bucket and of the old debt. -/
theorem reqTry_evicts (rate seed : Nat) (t t' : Table ReqNode) (k : ClientAddr) (now burst e : Nat)
    (hs : 0 < t.size) (h : reqTry rate seed t k now burst = some (e, t'))
    (hfull : t.put seed (reqStale rate now) k (reqNodeAfter now e (t.eff seed k)) = none)
    (x : ClientAddr × ReqNode) (hl : (t.bucket seed k).getLast? = some x) :
    t'.bucket seed k = (k, reqNodeAfter now e (t.eff seed k)) :: (t.bucket seed k).dropLast ∧
    t'.floor seed k = some { excess := (max (drained rate now x.2)
        (((t.floor seed k).map (drained rate now)).getD 0)), last := now } := by
  obtain ⟨-, -, hput⟩ := reqTry_some rate seed t t' k now burst e h
  rw [hput]
  exact putEvict_full t seed _ _ k _ hs hfull x hl

/-- Every request let through puts its key first in its list, so a list is ordered from the most
to the least recently written key (R69). -/
theorem reqTry_head (rate seed : Nat) (t t' : Table ReqNode) (k : ClientAddr) (now burst e : Nat)
    (hs : 0 < t.size) (h : reqTry rate seed t k now burst = some (e, t')) :
    (t'.bucket seed k).head? = some (k, reqNodeAfter now e (t.eff seed k)) := by
  obtain ⟨-, -, hput⟩ := reqTry_some rate seed t t' k now burst e h
  rw [hput]
  exact putEvict_head t seed _ _ k _ hs

/-- **Eviction does not reset a bucket (R69).** Whatever a request of another key does to the
table (keep, drop a stale state, evict), the state a key starts from is unchanged, or was a stale
one (leaked to below a fresh key's), or becomes a state written at `now` holding at least what is
left of the old one at `now` (`drained`). -/
theorem reqTry_other (rate seed : Nat) (t t' : Table ReqNode) (k k' : ClientAddr) (now burst e : Nat)
    (hs : 0 < t.size) (h : reqTry rate seed t k now burst = some (e, t')) (hk : k' ≠ k) :
    t'.eff seed k' = t.eff seed k' ∨ (∃ nd, t.eff seed k' = some nd ∧ reqStale rate now nd = true) ∨
      (∃ m, t'.eff seed k' = some m ∧ m.last = now ∧
        ∀ nd, t.eff seed k' = some nd → drained rate now nd ≤ m.excess) := by
  obtain ⟨-, -, hput⟩ := reqTry_some rate seed t t' k now burst e h
  rw [hput]
  exact (reqPut_other rate now seed t k k' _ hs hk).1

/-- **A request `limit_req` refuses changes no `limit_req` zone** (nginx accounts a request only
when all its zones let it through). -/
theorem limitDecide_refused_keeps (rz : List ReqZone) (cz : List ConnZone) (lim : Limiter) (k : ClientAddr)
    (now : Nat) (a : LimitAsk) (rg cg : Gate) (code : Nat)
    (hp : rg = .pending) (hr : (limitDecide rz cz lim k now a rg cg).2.1 = .refused code) :
    (limitDecide rz cz lim k now a rg cg).1.reqs = lim.reqs := by
  rcases (limitDecide_reqs rz cz lim k now a rg cg).2 with ⟨_, ⟨d, l, _, _, hg⟩ | ⟨_, hreqs, _⟩⟩ | ⟨_, hreqs, hg⟩
  · rw [hg] at hr; cases hr
  · exact hreqs
  · exact hreqs

/-- nginx's delay: none with `nodelay`; with `delay=d`, a request let through at level `e` above
`d · 1000` waits `(e − d · 1000) · 1000 / rate` ms (`ngx_http_limit_req_account`); at or below, none. -/
theorem limitDelayMs_spec (rate e : Nat) (d : Nat) :
    limitDelayMs rate e none = 0 ∧
    (e ≤ d * 1000 → limitDelayMs rate e (some d) = 0) ∧
    (d * 1000 < e → limitDelayMs rate e (some d) = (e - d * 1000) * 1000 / max 1 rate) := by
  refine ⟨rfl, fun h => by simp [limitDelayMs, h], fun h => by simp [limitDelayMs]; omega⟩

/-- `rate=` in nginx's units: `Nr/s` is `N · 1000` milli-requests per second, `Nr/m` is
`N · 1000 / 60` (rounded down, as nginx), and the default is `1r/s`. -/
theorem rateArg_vectors :
    rateArg [b!"$binary_remote_addr", b!"zone=one:10m", b!"rate=10r/s"] = .ok 10000 ∧
    rateArg [b!"$binary_remote_addr", b!"zone=one:10m", b!"rate=30r/m"] = .ok 500 ∧
    rateArg [b!"$binary_remote_addr", b!"zone=one:10m"] = .ok 1000 ∧
    (rateArg [b!"rate=0r/s"]).isOk = false := by decide +kernel

/-! ## `limit_conn`: requests in progress per client (R56) -/

/-- **The `limit_conn` count over every sequence of the shell's limiter calls.** From a fresh
limiter, for zone `z` and a client address: the count the zone keeps is the number of the
client's requests holding a place (`connHeld`: let through with `z` in their `limit_conn` list
and not yet finished), and it is at most `M` when every `limit_conn` line naming `z` has a limit of
at most `M`. -/
theorem limit_conn_bound (seed : Nat) (rz : List ReqZone) (cz : List ConnZone) (j : Nat) (z : ConnZone)
    (hz : cz[j]? = some z) (k : ClientAddr) (M : Nat) (evs : List LimEvent)
    (hM : ∀ now a rg cg c, LimEvent.ask k now a rg cg ∈ evs → connAskOf a.conns z = some c → c.max ≤ M) :
    ∃ t, (limAfter rz cz (Limiter.init seed rz cz) evs).conns[j]? = some t ∧
      connCount seed t k = connHeld rz cz z k (Limiter.init seed rz cz) evs 0 ∧
      connHeld rz cz z k (Limiter.init seed rz cz) evs 0 ≤ M := by
  have := connHeld_inv rz cz j z hz k M evs (Limiter.init seed rz cz) (Table.empty z.sets) 0
    (init_conns_get seed rz cz j z hz) (by rw [table_empty_size]; omega)
    (by unfold connCount; rw [table_empty_lookup]; rfl) (Nat.zero_le _) hM
  simpa [Limiter.init] using this

/-- A request is refused by `limit_conn` when its client already holds `max` places (nginx:
"limiting connections by zone"). -/
theorem connAcquire_at_limit (seed : Nat) (t : Table Nat) (k : ClientAddr) (m : Nat)
    (h : m ≤ connCount seed t k) : connAcquire seed t k m = none :=
  connAcquire_full seed t k m h

/-! ## Memory (R57) -/

/-- **Memory per zone is bounded.** After any sequence of the shell's limiter calls, every zone has
exactly `max 1 sets` lists of at most `zoneWays` (8) states each, `sets` being fixed by the
zone's size (`size / 64 / 8` lists for `limit_req_zone`, `size / 32 / 8` for `limit_conn_zone`):
a client cannot make the server keep more state than the configuration sized. -/
theorem limit_zone_memory (seed : Nat) (rz : List ReqZone) (cz : List ConnZone) (evs : List LimEvent) :
    ZonesOk rz cz (limAfter rz cz (Limiter.init seed rz cz) evs) :=
  limAfter_zonesOk rz cz evs _ (zonesOk_init seed rz cz)

/-! ## The order of the checks (R57) -/

/-- **A hop whose limits are undecided asks the limiter before anything else**: the loop stops
there with `Final.limit`, whatever the file system, the credentials and the user files (nothing
is `stat`ed, no `allow`/`deny` or `auth_basic` is evaluated). -/
theorem serveLoop_limit_ask (c : ServeCtx) (fuel : Nat) (np : NPath) (q : Option Bytes) (m : Bytes)
    (e : Option (Nat × List (Bytes × Bytes))) (hg : c.gate np (fuel + 1) = .ask) :
    serveLoop c (fuel + 1) np q m e = .done (.limit (c.limits np) (fuel + 1)) := by
  simp only [serveLoop, hg, ↓reduceIte]

/-- **A refusal of a limit is decided before `allow`/`deny` and `auth_basic`**: the hop that asked
answers the refusal status, whatever the credentials, the user files and the client's access
rules. -/
theorem hopAt_refused (c : ServeCtx) (np : NPath) (q : Option Bytes) (m : Bytes) (n code : Nat)
    (hg : c.gate np n = .refuse code) : c.hopAt np q m n = .done (.error code) := by
  unfold ServeCtx.hopAt; rw [hg]

/-- End to end: a request whose first location has undecided limits (and no `return`) is answered
`Final.limit` by `serveRequest`, for every credential, user file and file system. -/
theorem serveRequest_limit_first (h : HttpConf) (port : Nat) (req : Request) (vars : Server → Vars)
    (users : Bytes → List (Bytes × Bytes)) (o : Bytes → Option Kind) (sv : Server) (np : NPath)
    (hsv : selectServer h.servers port req.host = some sv) (hnp : normalizePath req.path = some np)
    (hs : sv.ret = none) (hl : ((selectLocation sv.locations np.uri).getD defaultLocation).ret = none)
    (hg : gateAt (vars sv).gates
      (effective h sv ((selectLocation sv.locations np.uri).getD defaultLocation)).limitAsk maxHops = .ask) :
    (serveRequest h port req vars users).run o =
      .limit (effective h sv ((selectLocation sv.locations np.uri).getD defaultLocation)).limitAsk maxHops := by
  rw [serveRequest_loop h port req vars users sv np hsv hnp]
  have hmax : maxHops = 9 + 1 := rfl
  rw [hmax] at hg ⊢
  have hlim : (ServeCtx.limits ⟨h, sv, req, vars sv, port, users, header? req.headers b!"authorization"⟩ np) =
      (effective h sv ((selectLocation sv.locations np.uri).getD defaultLocation)).limitAsk := by
    unfold ServeCtx.limits ServeCtx.eff ServeCtx.loc
    simp only [hs, hl, Option.isNone_none, Bool.and_self, ite_true]
  have hgate : (ServeCtx.gate ⟨h, sv, req, vars sv, port, users, header? req.headers b!"authorization"⟩
      np (9 + 1)) = .ask := by
    unfold ServeCtx.gate; rw [hlim]; exact hg
  rw [serveLoop_limit_ask _ 9 np _ _ _ hgate, hlim]
  rfl

/-- End to end: when the first location's limit refused the request at that hop and the location
has no `error_page` for the status, the answer is nginx's page for the status, the same for every
credential, user file and file system. -/
theorem serveRequest_limit_refused (h : HttpConf) (port : Nat) (req : Request) (vars : Server → Vars)
    (users : Bytes → List (Bytes × Bytes)) (o : Bytes → Option Kind) (sv : Server) (np : NPath) (code : Nat)
    (hsv : selectServer h.servers port req.host = some sv) (hnp : normalizePath req.path = some np)
    (hs : sv.ret = none) (hl : ((selectLocation sv.locations np.uri).getD defaultLocation).ret = none)
    (hg : gateAt (vars sv).gates
      (effective h sv ((selectLocation sv.locations np.uri).getD defaultLocation)).limitAsk maxHops = .refuse code)
    (hep : (((effective h sv ((selectLocation sv.locations np.uri).getD defaultLocation)).errorPages.getD []).lookup code) = none) :
    (serveRequest h port req vars users).run o =
      errorFinal h code (errorExtraHeaders (effective h sv ((selectLocation sv.locations np.uri).getD defaultLocation)) code ++
        addFor ((effective h sv ((selectLocation sv.locations np.uri).getD defaultLocation)).addHeaders.getD []) code) := by
  rw [serveRequest_loop h port req vars users sv np hsv hnp]
  have hmax : maxHops = 9 + 1 := rfl
  rw [hmax] at hg
  have hgate : (ServeCtx.gate ⟨h, sv, req, vars sv, port, users, header? req.headers b!"authorization"⟩
      np (9 + 1)) = .refuse code := by
    unfold ServeCtx.gate ServeCtx.limits ServeCtx.eff ServeCtx.loc
    simp only [hs, hl, Option.isNone_none, Bool.and_self, ite_true]
    exact hg
  rw [hmax]
  simp only [serveLoop]
  rw [if_neg (by rw [hgate]; intro e; cases e), run_andThen,
    hopAt_refused _ np req.query req.method (9 + 1) code hgate]
  simp only [Step.run, hopOf, ServeCtx.eff, ServeCtx.loc, hep, SStep.run]

/-- **Each question decides a gate.** When a hop asks (`limitAsks`), the limiter's answer leaves
fewer undecided gates, and the hop does not ask again when the request is run with the answer
(`Gates.after`): it answers the refusal or goes on. So the shell asks at most twice per request. -/
theorem limitDecide_progress (rz : List ReqZone) (cz : List ConnZone) (lim : Limiter) (k : ClientAddr)
    (now : Nat) (a : LimitAsk) (g : Gates) (n : Nat) (hask : limitAsks a g.req g.conn = true) :
    let r := limitDecide rz cz lim k now a g.req g.conn
    gateAt (g.after n r.2.1 r.2.2.1) a n ≠ .ask := by
  intro r
  suffices h : (g.after n r.2.1 r.2.2.1).refusedAt n ≠ none ∨ limitAsks a r.2.1 r.2.2.1 = false by
    unfold gateAt
    rcases h with h | h
    · cases hc : (g.after n r.2.1 r.2.2.1).refusedAt n with
      | none => exact absurd hc h
      | some c => intro e; cases e
    · split
      · intro e; cases e
      · have : limitAsks a (g.after n r.2.1 r.2.2.1).req (g.after n r.2.1 r.2.2.1).conn = false := h
        rw [this]; intro e; cases e
  have hr : r = limitDecide rz cz lim k now a g.req g.conn := rfl
  unfold limitDecide at hr
  by_cases hp : (g.req == .pending && !a.reqs.isEmpty) = true
  · rw [if_pos hp] at hr
    have hgp : g.req = .pending := by simp at hp; exact hp.1
    cases hq : reqAll rz lim k now a.reqs with
    | none =>
      rw [hq] at hr; rw [hr]; left
      simp [Gates.after, Gates.refusedAt, hgp, Gate.code]
    | some ld =>
      obtain ⟨l, d⟩ := ld
      rw [hq] at hr
      dsimp only at hr
      unfold limitDecide.connStage at hr
      split at hr
      · rename_i hc
        have hcp : g.conn = .pending := by simp at hc; exact hc.1
        split at hr
        · rw [hr]; right; simp [limitAsks]
        · rw [hr]; left; simp [Gates.after, Gates.refusedAt, Gate.code, hcp]
      · rename_i hc
        rw [hr]; right
        simp only [limitAsks]
        simpa using hc
  · rw [if_neg hp] at hr
    have hc : (g.conn == .pending && !a.conns.isEmpty) = true := by
      unfold limitAsks at hask
      simp only [hp, Bool.false_or] at hask; exact hask
    have hcp : g.conn = .pending := by simp at hc; exact hc.1
    unfold limitDecide.connStage at hr
    rw [if_pos hc] at hr
    split at hr
    · rw [hr]; right
      simp only [limitAsks]
      have : (g.req == .pending && !a.reqs.isEmpty) = false := by simpa using hp
      rw [this]; simp
    · rw [hr]; left; simp [Gates.after, Gates.refusedAt, Gate.code, hcp]

/-! ## Refused by `nginx -t`: nested locations, regex server names, `error_page … =code` (R59)

leannginx implements none of the three; these theorems say that no accepted configuration has one,
wherever it stands (stated over the directive tree `nginx -t` read, for every configuration). -/

/-- What leannginx does not implement and `nginx -t` refuses wherever it stands: a `server_name`
argument starting with `~` (a regex name) and an `error_page` code written `=code`. -/
def Unsupported (c : Directive) : Prop :=
  (c.name = b!"server_name" ∧ ∃ a ∈ c.args, a.head? = some 126) ∨
  (c.name = b!"error_page" ∧ ∃ a ∈ c.args.dropLast, a.head? = some 61)

/-- An accepted directive is not `Unsupported` (`argsError` refuses both forms). -/
theorem accepted_supported (ctx : Ctx) (c : Directive) (h : Accepted ctx c) : ¬ Unsupported c := by
  have ha : argsError c = none := h.2.1
  rintro (⟨hn, a, ha', hs⟩ | ⟨hn, a, ha', hs⟩)
  · have h1 : expandingDirectives.contains b!"server_name" = false := by decide +kernel
    have h2 : literalDirectives.contains b!"server_name" = false := by decide +kernel
    have h3 : (b!"server_name" == b!"server_name") = true := by decide +kernel
    have hc : (c.name == b!"server_name" && c.args.any (·.head? == some 126)) = true := by
      rw [hn, h3, Bool.true_and]; exact List.any_eq_true.mpr ⟨a, ha', by simp [hs]⟩
    unfold argsError at ha
    rw [if_neg (by rw [hn, h1]; exact Bool.false_ne_true),
      if_neg (by rw [hn, h2]; exact Bool.false_ne_true), if_pos hc] at ha
    cases ha
  · have h1 : expandingDirectives.contains b!"error_page" = false := by decide +kernel
    have h2 : literalDirectives.contains b!"error_page" = true := by decide +kernel
    have h3 : (b!"error_page" == b!"error_page") = true := by decide +kernel
    have h4 : (b!"error_page" == b!"index") = false := by decide +kernel
    have hc : (c.name == b!"error_page" && c.args.dropLast.any (·.head? == some 61)) = true := by
      rw [hn, h3, Bool.true_and]; exact List.any_eq_true.mpr ⟨a, ha', by simp [hs]⟩
    unfold argsError at ha
    rw [if_neg (by rw [hn, h1]; exact Bool.false_ne_true), if_pos (by rw [hn, h2])] at ha
    split at ha
    · cases ha
    · rw [if_neg (by rw [hn, h4, Bool.false_and]; exact Bool.false_ne_true), if_pos hc] at ha
      cases ha

/-- A directive accepted inside a location is never a `location`: nested locations are refused. -/
theorem accepted_location_no_location (c : Directive) (h : Accepted .location c) :
    c.name ≠ b!"location" := by
  intro hn
  have hk : Known.ofName b!"location" = some .location := Known.ofName_self .location
  rcases h.2.2 with ⟨k, hk', hc⟩ | ⟨hk', _⟩
  · rw [hn, hk] at hk'; cases hk'; revert hc; decide +kernel
  · rw [hn, hk] at hk'; cases hk'

/-- **No nested location, regex server name or `error_page … =code` in an accepted
configuration.** For every configuration `nginx -t` accepts: no directive of `http`, of any
`server` or of any `location` is a regex `server_name` or an `error_page` with `=code`, and no
directive of a location is itself a `location`. -/
theorem elabConfig_refuses_unsupported (ds : List Directive) (cfg : Config) (w : List String)
    (h : elabConfig ds = .ok (cfg, w)) :
    ∃ hd hb, httpDirs ds = [hd] ∧ hd.block = some hb ∧ (∀ c ∈ hb, ¬ Unsupported c) ∧
      ∀ sd ∈ serverDirs hb, ∃ sb, sd.block = some sb ∧ (∀ c ∈ sb, ¬ Unsupported c) ∧
        ∀ ld ∈ locDirs sb, ∃ lb, ld.block = some lb ∧
          ∀ c ∈ lb, ¬ Unsupported c ∧ c.name ≠ b!"location" := by
  obtain ⟨_, _, hd, hb, h1, h2, h3, h4⟩ := elabConfig_closed_world ds cfg w h
  refine ⟨hd, hb, h1, h2, fun c hc => accepted_supported _ c (h3 c hc), fun sd hsd => ?_⟩
  obtain ⟨sb, hsb, hs1, hs2⟩ := h4 sd hsd
  refine ⟨sb, hsb, fun c hc => accepted_supported _ c (hs1 c hc), fun ld hld => ?_⟩
  obtain ⟨lb, hlb, hl⟩ := hs2 ld hld
  exact ⟨lb, hlb, fun c hc =>
    ⟨accepted_supported _ c (hl c hc), accepted_location_no_location c (hl c hc)⟩⟩

/-- The three refusals on concrete directives. -/
theorem vector_unsupported_refused :
    (argsError (.mk b!"server_name" [b!"~^www.example$"] none)).isSome = true ∧
    (argsError (.mk b!"error_page" [b!"404", b!"=200", b!"/e.html"] none)).isSome = true ∧
    argsError (.mk b!"error_page" [b!"404", b!"/e.html"] none) = none ∧
    argsError (.mk b!"server_name" [b!"example.com"] none) = none := by
  decide +kernel

/-! ## The cost of `auth_basic` (R60) -/

/-- **One password check costs the same for every user name and every password up to 64 bytes**:
`workBound 64 R + 1` SHA-256 compressions (`R` the user file's largest `rounds`, at least 1000),
one visit of each entry of the user file, and 43 compared encoding bytes, whether the user exists,
whether its hash is usable, and whatever the password's bytes. -/
theorem authCost_uniform (users : List (Bytes × Bytes)) (u u' pw pw' : Bytes)
    (hp : pw.length ≤ uniformPasswordLen) (hp' : pw'.length ≤ uniformPasswordLen) :
    (checkRun users u pw).2 = (checkRun users u' pw').2 ∧
      (checkRun users u pw).2 = ⟨workBound uniformPasswordLen (fileRounds users) + 1, users.length, 43⟩ := by
  have h1 := checkRun_cost users u pw (by unfold uniformPasswordLen maxPasswordLen at *; omega)
  have h2 := checkRun_cost users u' pw' (by unfold uniformPasswordLen maxPasswordLen at *; omega)
  have c1 : capLen pw.length = uniformPasswordLen := by unfold capLen; omega
  have c2 : capLen pw'.length = uniformPasswordLen := by unfold capLen; omega
  rw [c1] at h1; rw [c2] at h2
  exact ⟨h1.trans h2.symm, h1⟩

/-- Above 64 bytes (up to `maxPasswordLen`), the cost depends on the password's length only (a
length the client chose and knows), never on the user name, the stored hash or the password's
bytes. -/
theorem authCost_length_only (users : List (Bytes × Bytes)) (u u' pw pw' : Bytes)
    (hl : pw.length = pw'.length) (hp : pw.length ≤ maxPasswordLen) :
    (checkRun users u pw).2 = (checkRun users u' pw').2 := by
  rw [checkRun_cost users u pw hp, checkRun_cost users u' pw' (hl ▸ hp), hl]

/-- The request's whole auth cost (`basicOkCost`): for credentials with passwords up to 64 bytes,
the same for every user name and password. -/
theorem basicOkCost_uniform (users : List (Bytes × Bytes)) (authz authz' : Option Bytes) (u u' pw pw' : Bytes)
    (h : authz.bind basicCreds = some (u, pw)) (h' : authz'.bind basicCreds = some (u', pw'))
    (hp : pw.length ≤ uniformPasswordLen) (hp' : pw'.length ≤ uniformPasswordLen) :
    basicOkCost users authz = basicOkCost users authz' := by
  unfold basicOkCost
  rw [h, h']
  have n1 : ¬ maxPasswordLen < pw.length := by unfold maxPasswordLen uniformPasswordLen at *; omega
  have n2 : ¬ maxPasswordLen < pw'.length := by unfold maxPasswordLen uniformPasswordLen at *; omega
  simp only [n1, n2, decide_false, Bool.false_eq_true, ↓reduceIte]
  exact (authCost_uniform users u u' pw pw' hp hp').1

/-- The comparison of the encodings runs 43 steps without an early exit and is equality
(`ctEq`). -/
theorem ctEq_is_eq (a b : List UInt8) (ha : a.length = 43) : ctEq a b = true ↔ a = b := ctEq_iff a b ha

/-- The cost model counts what `LeanTLS.SHA256.hash` runs: a message of `n` bytes is padded to
`shaBlocks n` blocks of 64 bytes (FIPS 180-4 §5.1.1). -/
theorem shaBlocks_is_pad (m : ByteArray) : (LeanTLS.SHA256.pad m).size / 64 = shaBlocks m.size :=
  shaBlocks_pad m

/-- The check that runs decides as `basicOk` (`basicOk_eq_timed`, registered with `@[csimp]`, so
the binary runs `basicOkTimed`), and it is `checkRun`'s answer. -/
theorem basicOk_runs_checkRun (users : List (Bytes × Bytes)) (u p : Bytes) (authz : Option Bytes)
    (h : authz.bind basicCreds = some (u, p)) (hl : p.length ≤ maxPasswordLen) :
    basicOk users authz = (checkRun users u p).1 := by
  rw [basicOk_eq_timed]
  unfold basicOkTimed
  rw [h]
  simp only [show ¬ maxPasswordLen < p.length by omega, decide_false, Bool.false_eq_true, ↓reduceIte]

end LeanNginx.Spec
