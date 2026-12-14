import LeanNginxSpec.Vocabulary
/-!
# Secondary specs: ResourceLimits

The requirements these primary specs are made of, each stated in full as a `def … : Prop`
with its requirement text (sentence, details, source). The statements are those of
`SRC/LEAN/PROOFS/LeanNginx/Requirements.lean`; the proof of each spec, under the same name in
`SRC/LEAN/PROOFS/LeanNginxProofs/SECONDARY_SPECS/ResourceLimits.lean`, is that theorem, so Lean checks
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
**R42b. The connection loop's resources are bounded.** Before each read of a request head the
buffer holds at most `maxHead` (32 KiB) bytes (one read adds at most 64 KiB); a pending
`Content-Length` body is read only up to `bodyStart + Content-Length`, at most `maxHead + 3` plus
`client_max_body_size`; an answered body is exactly `Content-Length` bytes, within the limit; a
chunked body's decoded bytes plus the declared size of the chunk being read stay within the limit
at every piece (R34); bodies are held in memory, so `client_max_body_size 0` means 64 MiB
(`bodyLimit`). The upstream's response head is at most `maxHead`, and the bytes held while waiting
for it too. Deadlines: a request head must arrive whole within 60 s (`client_header_timeout`) on
a new connection and within `keepalive_timeout` on a kept-alive one (`headTimeoutMs`), each read
of a body within 60 s (`client_body_timeout`), each write within 60 s (`send_timeout`), and the
upstream's head and each read of its body within 60 s (`proxy_read_timeout`).
Trusted (not proved): that the shell's sweeper enforces these deadlines (it cancels overdue reads
and aborts overdue writes once a second) and that `worker_connections` caps connections.
Source: nginx `client_header_timeout`, `client_body_timeout`, `send_timeout`,
`keepalive_timeout`, `client_max_body_size`, `proxy_read_timeout`; CWE-400.
-/
def R42b_resource_bounds : Prop :=
    (∀ buf k mb k', connStep buf k mb = .readHead k' → buf.size ≤ maxHead) ∧
    (∀ buf k mb req need, connStep buf k mb = .readBody req need →
      buf.size < need ∧ need ≤ maxHead + 3 + mb ∧ req.contentLength ≤ mb) ∧
    (∀ buf k mb req line body rest, connStep buf k mb = .serve req line body rest →
      body.size = req.contentLength ∧ req.contentLength ≤ mb) ∧
    (∀ limit st total piece st' t' out, chunkNext limit st total piece = (.more st' t', out) →
      t' + st'.pending ≤ limit) ∧
    (∀ h : HttpConf, bodyLimit h ≤ max maxBodyBuffered (h.s.maxBody.getD 0) ∧
      (h.s.maxBody = none → bodyLimit h = 1048576) ∧ (h.s.maxBody = some 0 → bodyLimit h = maxBodyBuffered)) ∧
    (∀ buf k h rest, upHeadStep buf k = .head h rest → h.size ≤ maxHead) ∧
    (∀ buf k k', upHeadStep buf k = .more k' → buf.size ≤ maxHead) ∧
    maxHead = 32768 ∧ maxBodyBuffered = 67108864 ∧
    (∀ h : HttpConf, headTimeoutMs h true = 60000 ∧ headTimeoutMs h false = h.keepaliveTimeout * 1000) ∧
    clientBodyTimeoutMs = 60000 ∧ sendTimeoutMs = 60000 ∧ upstreamTimeoutMs = 60000

/--SECONDARY SPEC
**R55. `limit_req` lets a client through at the configured rate, plus the burst.** nginx:
"the leaky bucket method … requests are processed at a defined rate … excessive requests are
delayed until their number exceeds the maximum burst size in which case the request is terminated
with an error" (503 by default, `limit_req_status`). Over every sequence of the shell's limiter
calls from a fresh limiter, in clock order, the requests of one client address that a zone with
rate `r` (milli-requests per second) lets through during any window `[t0, t1]` (ms) satisfy
`10^6 · count ≤ r · (t1 − t0) + 10^6 · (B + 1)`, `B` the largest `burst` of the lines naming the
zone, whatever the other clients do (`+ 1`: nginx lets through the request that finds the bucket
empty). The bound is reached: with `burst=0` a client's first request passes and a second one in
the same millisecond is refused. A request let through waits nginx's delay: none with `nodelay`,
`(e − d·1000)·1000 / r` ms above `delay=d`.
Source: nginx `ngx_http_limit_req_module` (`limit_req`, `limit_req_zone`, `limit_req_status`);
CWE-770, CWE-307.
-/
def R55_limit_req : Prop :=
    (∀ (seed : Nat) (rz : List ReqZone) (cz : List ConnZone) (j : Nat) (z : ReqZone), rz[j]? = some z →
      ∀ (evs : List LimEvent) (k : ClientAddr) (t0 t1 B : Nat),
        List.Pairwise (fun a b => a.time ≤ b.time) evs →
        (∀ now a rg cg r, LimEvent.ask k now a rg cg ∈ evs → reqAskOf a.reqs z = some r → r.burst ≤ B) →
        1000000 * reqPassed rz cz z k t0 t1 (Limiter.init seed rz cz) evs ≤
          z.rate * (t1 - t0) + 1000000 * (B + 1)) ∧
    (∀ (rate seed : Nat) (t : Table ReqNode) (k : ClientAddr) (now : Nat), 0 < t.size →
      t.eff seed k = none →
      ∃ t1, reqTry rate seed t k now 0 = some (0, t1) ∧ reqTry rate seed t1 k now 0 = none) ∧
    (∀ (rate seed : Nat) (t : Table ReqNode) (k : ClientAddr) (now burst e : Nat) (t' : Table ReqNode),
      0 < t.size → reqTry rate seed t k now burst = some (e, t') → ∀ n, t.lookup seed k = some n →
        e = (n.excess + 1000) - rate * (now - n.last) / 1000 ∧ e ≤ burst * 1000 ∧
        t'.lookup seed k = some ⟨e, if now - n.last = 0 then n.last else now⟩) ∧
    (∀ rate e d : Nat, limitDelayMs rate e none = 0 ∧
      (e ≤ d * 1000 → limitDelayMs rate e (some d) = 0) ∧
      (d * 1000 < e → limitDelayMs rate e (some d) = (e - d * 1000) * 1000 / max 1 rate))

/--SECONDARY SPEC
**R56. `limit_conn` caps the requests in progress per client.** nginx: "limit the number of
connections per the defined key … only connections with a request being processed are counted"
(503 by default, `limit_conn_status`). Over every sequence of the shell's limiter calls from a
fresh limiter, the count a zone keeps for a client address is exactly the number of its requests
that took a place and have not finished, and it never exceeds the largest `limit_conn` number of
the lines naming the zone; a request that finds the count at the limit is refused.
Source: nginx `ngx_http_limit_conn_module` (`limit_conn`, `limit_conn_zone`, `limit_conn_status`);
CWE-770.
-/
def R56_limit_conn : Prop :=
    (∀ (seed : Nat) (rz : List ReqZone) (cz : List ConnZone) (j : Nat) (z : ConnZone), cz[j]? = some z →
      ∀ (k : ClientAddr) (M : Nat) (evs : List LimEvent),
        (∀ now a rg cg c, LimEvent.ask k now a rg cg ∈ evs → connAskOf a.conns z = some c → c.max ≤ M) →
        ∃ t, (limAfter rz cz (Limiter.init seed rz cz) evs).conns[j]? = some t ∧
          connCount seed t k = connHeld rz cz z k (Limiter.init seed rz cz) evs 0 ∧
          connHeld rz cz z k (Limiter.init seed rz cz) evs 0 ≤ M) ∧
    (∀ (seed : Nat) (t : Table Nat) (k : ClientAddr) (m : Nat), m ≤ connCount seed t k →
      connAcquire seed t k m = none)

/--SECONDARY SPEC
**R57. Limits come before access control and authentication, each is decided once, and a
zone's memory is bounded.** nginx runs `limit_req` and `limit_conn` in the pre-access phase,
before `allow`/`deny` and `auth_basic` (access phase), once per request. A hop whose limits are
undecided stops before any `stat`, access rule or password check to ask the limiter; a refusal
is answered by the hop that asked, whatever the credentials, user files and access rules; the
limiter's answer leaves the hop nothing more to ask, so the shell asks at most twice per request
(once for `limit_req`, once for `limit_conn`). After any sequence of calls every zone has exactly
its configured number of lists (`size/64/8` for `limit_req_zone`, `size/32/8` for
`limit_conn_zone`) of at most 8 states each (and one debt state per list), so no client can make
the server keep more state than the configuration sized.
Source: nginx phases (`NGX_HTTP_PREACCESS_PHASE` before `NGX_HTTP_ACCESS_PHASE`),
`limit_req_zone`/`limit_conn_zone` `size`; CWE-770, CWE-400.
-/
def R57_limit_order_memory : Prop :=
    (∀ (seed : Nat) (rz : List ReqZone) (cz : List ConnZone) (evs : List LimEvent),
      ZonesOk rz cz (limAfter rz cz (Limiter.init seed rz cz) evs)) ∧
    (∀ (c : ServeCtx) (fuel : Nat) (np : NPath) (q : Option Bytes) (m : Bytes)
      (e : Option (Nat × List (Bytes × Bytes))), c.gate np (fuel + 1) = .ask →
      serveLoop c (fuel + 1) np q m e = .done (.limit (c.limits np) (fuel + 1))) ∧
    (∀ (c : ServeCtx) (np : NPath) (q : Option Bytes) (m : Bytes) (n code : Nat),
      c.gate np n = .refuse code → c.hopAt np q m n = .done (.error code)) ∧
    (∀ (rz : List ReqZone) (cz : List ConnZone) (lim : Limiter) (k : ClientAddr) (now : Nat)
      (a : LimitAsk) (g : Gates) (n : Nat), limitAsks a g.req g.conn = true →
      gateAt (g.after n (limitDecide rz cz lim k now a g.req g.conn).2.1
        (limitDecide rz cz lim k now a g.req g.conn).2.2.1) a n ≠ .ask)

/--SECONDARY SPEC
**R67. A `limit_req` delay is waited exactly, and `limit_conn` places are given back on every
exit path.** The shell's request code (`Shell.handle`, which `lnginx` runs for every request; it
runs `answerRequest`, asks the worker's limiter when a hop's limits are undecided, waits, runs
again and answers) over the model, in every world (any limiter state shared with other
connections, any clock, files, network; failed writes, upstream failures and exceptions
included): the limiter calls and waits it makes are a `LimLog` of the connection's client: every
wait directly follows the question that decided it and lasts exactly the delay that question's
reply gave (nginx: "excessive requests are delayed"), and every question whose reply took
`limit_conn` places is matched by exactly one `free` of exactly those places, after everything the
request did after the question (the answer, the file, the proxy's relay), whether that returned or
threw (nginx: "only connections with a request being processed are counted"); the answer itself
never touches the limiter. The limiter's clock never goes back (`limTrans` uses `max now last`),
so the calls of all connections, in the order the mutex takes them, are `LimEvent`s in time
order whose limiter is `limAfter` of them; hence R55's window bound holds for the shell's calls
with no assumption on the connections' clocks or interleaving.
Trusted: that `Main.ioOps.limit` applies `limTrans` to the shared state under one mutex and that
`Main.ioOps.sleep` waits the given milliseconds (`Std.Async.sleep`).
Source: nginx `ngx_http_limit_req_module`, `ngx_http_limit_conn_module`; CWE-770.
-/
def R67_limiter_io : Prop :=
  ∀ (S : Snap) (cx : Shell.Ctx) (ch : Chan) (sc : Bytes) (sni : Option Bytes),
    (∀ (req : Request) (body : ByteArray) (w : World), ∃ L,
      (run (Shell.handle (mops S) cx (mLink ch sc sni) req body) w).2.lio = w.lio ++ L ∧
      LimLog cx.client L) ∧
    (∀ (rz : List ReqZone) (cz : List ConnZone) (c : LimCall) (s : LimState),
      s.2 ≤ (limTrans rz cz c s).2.2) ∧
    (∀ (rz : List ReqZone) (cz : List ConnZone) (cs : List LimCall) (s : LimState),
      List.Pairwise (fun a b => a.time ≤ b.time) (limTransRun rz cz s cs).2 ∧
      (limTransRun rz cz s cs).1.1 = limAfter rz cz s.1 (limTransRun rz cz s cs).2) ∧
    (∀ (seed : Nat) (rz : List ReqZone) (cz : List ConnZone) (j : Nat) (z : ReqZone),
      rz[j]? = some z → ∀ (cs : List LimCall) (k : ClientAddr) (t0 t1 B : Nat),
      (∀ now a rg cg r, LimEvent.ask k now a rg cg ∈ (limTransRun rz cz (Limiter.init seed rz cz, 0) cs).2 →
        reqAskOf a.reqs z = some r → r.burst ≤ B) →
      1000000 * reqPassed rz cz z k t0 t1 (Limiter.init seed rz cz)
          (limTransRun rz cz (Limiter.init seed rz cz, 0) cs).2 ≤
        z.rate * (t1 - t0) + 1000000 * (B + 1))

/--SECONDARY SPEC
**R69. A full `limit_req` zone evicts the least recently used state instead of refusing new
clients, without resetting anyone's bucket.** nginx: "If the zone storage is exhausted, the least
recently used state is removed" (`limit_req_zone`); for `limit_conn` "the server will return the
error" when the zone is full (R56 keeps that). A request is refused by a zone exactly when its
level is above `burst · 1000`, never for lack of room. When its key has no state and the key's list
(at most 8 states) has neither a free place nor a stale state, the list's last pair, the least
recently written one (every request let through puts its key first), is evicted, and what is left
of its bucket is kept as the list's debt (the larger of it and the old debt, written at `now`).
For every other key, the state it starts from is kept, or was stale, or becomes a state written at
`now` holding at least what was left of it, so R55's window bound holds for every key whatever
the other addresses do; the zone's memory stays as sized (R57). Difference from nginx: nginx
evicts per zone and starts the next key from an empty bucket; here a key starts from its list's
debt until it has leaked.
Source: nginx `ngx_http_limit_req_module` (`limit_req_zone`, `ngx_http_limit_req_expire`); CWE-770.
-/
def R69_limit_req_evicts : Prop :=
    (∀ (rate seed : Nat) (t : Table ReqNode) (k : ClientAddr) (now burst : Nat),
      reqTry rate seed t k now burst = none ↔ burst * 1000 < reqLevel rate now (t.eff seed k)) ∧
    (∀ (rate seed : Nat) (t t' : Table ReqNode) (k : ClientAddr) (now burst e : Nat), 0 < t.size →
      reqTry rate seed t k now burst = some (e, t') →
      (t'.bucket seed k).head? = some (k, reqNodeAfter now e (t.eff seed k)) ∧
      (t.put seed (reqStale rate now) k (reqNodeAfter now e (t.eff seed k)) = none →
        ∀ x, (t.bucket seed k).getLast? = some x →
          t'.bucket seed k = (k, reqNodeAfter now e (t.eff seed k)) :: (t.bucket seed k).dropLast ∧
          t'.floor seed k = some { excess := (max (drained rate now x.2)
            (((t.floor seed k).map (drained rate now)).getD 0)), last := now }) ∧
      ∀ k', k' ≠ k →
        t'.eff seed k' = t.eff seed k' ∨ (∃ nd, t.eff seed k' = some nd ∧ reqStale rate now nd = true) ∨
        (∃ m, t'.eff seed k' = some m ∧ m.last = now ∧
          ∀ nd, t.eff seed k' = some nd → drained rate now nd ≤ m.excess))

end LeanNginxSpec
