import LeanNginx.SpecCond
import LeanNginx.SpecConfig
import LeanNginx.SpecProxy2
import LeanNginx.SpecRfc
/-!
# Virtual hosts, redirects and the request line: what the server sees and what it sends back

* **The local address** (`localServers`, `HttpConf.atLocal`): a connection only reaches the servers
  of the address it was accepted on (nginx-tests `http_listen.t`, `http_server_name.t`).
* **Server choice is nginx's order, not just a valid choice**: the first exact name, else the first
  of the longest matching wildcards, else the `default_server`, else the first server.
* **`Location`** (`redirectLocation`, `redirectTarget`, `answerRequest`): every `Location` the
  server sends is a path with exactly one leading slash, an absolute URL with a non-empty host
  that the configured text wrote, or a relative path; or a configuration literal (`error_page`
  URL, `add_header`). `GET //evil.com/x` cannot become a redirect to `evil.com` (CWE-601).
* **`nginx -t`**: a redirect that uses `$server_name` in a server without a name is refused.
* **Request line**: `parseVersion` exactly; response header names are `tchar`s.

Same rules as `Spec.lean`: every theorem has a docstring, vectors are kernel-checked,
`./audit.sh` checks the axioms.
-/

set_option linter.unusedSimpArgs false

namespace LeanNginx.Spec
open LeanNginx LeanNginx.Proofs

/-! ## 1. The connection's local address -/

theorem keepListens_some (p : Listen → Bool) (sv s : Server) (h : Server.keepListens p sv = some s) :
    s = { sv with listens := sv.listens.filter p } ∧ sv.listens.filter p ≠ [] := by
  unfold Server.keepListens at h
  split at h
  · cases h
  · rename_i hne
    cases h
    refine ⟨rfl, fun he => hne ?_⟩
    rw [he]; rfl

theorem keepListens_none (p : Listen → Bool) (sv : Server) (h : Server.keepListens p sv = none) :
    ∀ l ∈ sv.listens, p l = false := by
  unfold Server.keepListens at h
  split at h
  · rename_i he
    intro l hl
    have hnil : sv.listens.filter p = [] := List.isEmpty_iff.mp he
    have := List.filter_eq_nil_iff.mp hnil l hl
    simpa using this
  · cases h

theorem onAddr_iff (l : Listen) (la : ClientAddr) (port : Nat) :
    l.onAddr la port = true ↔
      l.port = port ∧ la.unmapped ≠ .unknown ∧ listenAddr l = some la.unmapped := by
  simp [Listen.onAddr, and_assoc]

theorem onAny_iff (l : Listen) (port : Nat) :
    l.onAny port = true ↔ l.port = port ∧ listenAddr l = none := by
  simp [Listen.onAny]

theorem localServers_mem (servers : List Server) (la : ClientAddr) (port : Nat) (s : Server)
    (hs : s ∈ localServers servers la port) :
    ∃ s0 ∈ servers, s = { s0 with listens := s.listens } ∧ s.listens ≠ [] ∧
      ∀ l ∈ s.listens, l ∈ s0.listens ∧
        (l.onAddr la port = true ∨
         (l.onAny port = true ∧ ∀ s' ∈ servers, ∀ l' ∈ s'.listens, l'.onAddr la port = false)) := by
  unfold localServers at hs
  dsimp only at hs
  split at hs
  · rename_i he
    obtain ⟨s0, hs0, hk⟩ := List.mem_filterMap.mp hs
    obtain ⟨rfl, hne⟩ := keepListens_some _ _ _ hk
    refine ⟨s0, hs0, rfl, hne, fun l hl => ?_⟩
    have hl' := List.mem_filter.mp hl
    refine ⟨hl'.1, Or.inr ⟨hl'.2, ?_⟩⟩
    intro s' hs' l' hl''
    have hnil := List.isEmpty_iff.mp he
    have hk' : Server.keepListens (·.onAddr la port) s' = none :=
      List.filterMap_eq_nil_iff.mp hnil s' hs'
    exact keepListens_none _ _ hk' l' hl''
  · obtain ⟨s0, hs0, hk⟩ := List.mem_filterMap.mp hs
    obtain ⟨rfl, hne⟩ := keepListens_some _ _ _ hk
    refine ⟨s0, hs0, rfl, hne, fun l hl => ?_⟩
    have hl' := List.mem_filter.mp hl
    exact ⟨hl'.1, Or.inl hl'.2⟩

/-- **A server is only reached through an address it listens on.** For every configuration,
local address `la` (what `getsockname` reports for the connection; `unknown` if it could not be
read), port and host: the server chosen among `localServers` is a configured server `s0`,
restricted to some of its own `listen`s, and each of them is on the connection's port and either
names `la` itself (IPv4-mapped IPv6 read as IPv4), or listens on every address while no server at
all names `la` on that port. So `listen 127.0.0.1:8080; server_name admin.internal;` is never
chosen for a connection to another address, whatever `Host` it sends, and when the connection is
to `127.0.0.1:8080`, the servers that name that address are the only candidates. -/
theorem selectServer_local (servers : List Server) (la : ClientAddr) (port : Nat)
    (host : Option Bytes) (s : Server)
    (h : selectServer (localServers servers la port) port host = some s) :
    ∃ s0 ∈ servers, s = { s0 with listens := s.listens } ∧ s.listens ≠ [] ∧
      ∀ l ∈ s.listens, l ∈ s0.listens ∧ l.port = port ∧
        ((la.unmapped ≠ .unknown ∧ listenAddr l = some la.unmapped) ∨
         (listenAddr l = none ∧ ∀ s' ∈ servers, ∀ l' ∈ s'.listens, l'.port = port →
            la.unmapped = .unknown ∨ listenAddr l' ≠ some la.unmapped)) := by
  have hm := (selectServer_port _ port host s h).1
  obtain ⟨s0, hs0, he, hne, hl⟩ := localServers_mem servers la port s hm
  refine ⟨s0, hs0, he, hne, fun l hls => ?_⟩
  obtain ⟨hl0, hor⟩ := hl l hls
  rcases hor with h1 | ⟨h1, h2⟩
  · obtain ⟨hp, hu, ha⟩ := (onAddr_iff l la port).mp h1
    exact ⟨hl0, hp, Or.inl ⟨hu, ha⟩⟩
  · obtain ⟨hp, ha⟩ := (onAny_iff l port).mp h1
    refine ⟨hl0, hp, Or.inr ⟨ha, fun s' hs' l' hl' hp' => ?_⟩⟩
    have h3 := h2 s' hs' l' hl'
    by_cases hu : la.unmapped = .unknown
    · exact Or.inl hu
    · right
      intro hc
      have h4 : l'.onAddr la port = true := (onAddr_iff l' la port).mpr ⟨hp', hu, hc⟩
      rw [h4] at h3
      cases h3

/-- The servers the shell answers a connection with are those of `HttpConf.atLocal`. -/
theorem atLocal_servers (h : HttpConf) (la : ClientAddr) (port : Nat) :
    (h.atLocal la port).servers = localServers h.servers la port := rfl

/-- The reviewer's counterexample (D3), fixed: `listen 127.0.0.1:8080` for `admin.internal` and
`listen 8080 default_server` for `www.example`. A client of a public address that sends
`Host: admin.internal` gets `www.example` (server 1); the admin server answers only connections
to 127.0.0.1. A connection to `::ffff:127.0.0.1` (dual-stack) counts as 127.0.0.1. -/
theorem vector_listen_address :
    let lA : Listen := { addr := some "127.0.0.1", port := 8080, default := false }
    let lW : Listen := { addr := none, port := 8080, default := true }
    let admin : Server := { idx := 0, names := [b!"admin.internal"], listens := [lA] }
    let www : Server := { idx := 1, names := [b!"www.example"], listens := [lW] }
    (selectServer (localServers [admin, www] (.v4 0xCB007109) 8080) 8080
        (some b!"admin.internal")).map (·.idx) = some 1 ∧
    (selectServer (localServers [admin, www] (.v4 0x7F000001) 8080) 8080
        (some b!"admin.internal")).map (·.idx) = some 0 ∧
    (selectServer (localServers [admin, www] (.v4 0x7F000001) 8080) 8080
        (some b!"www.example")).map (·.idx) = some 0 ∧
    (selectServer (localServers [admin, www] (.v6 0xFFFF7F000001) 8080) 8080
        (some b!"admin.internal")).map (·.idx) = some 0 ∧
    (selectServer (localServers [admin, www] .unknown 8080) 8080
        (some b!"admin.internal")).map (·.idx) = some 1 := by
  decide +kernel

/-- `nginx -t` keeps only addresses it can match: `*`, `0.0.0.0` and a bare port are every
address; a host name is refused (it could be neither bound nor matched). -/
theorem vector_listen_parse :
    (parseListen [b!"0.0.0.0:8080"]).toOption.map (fun l => (l.addr.isNone, l.port)) = some (true, 8080) ∧
    (parseListen [b!"*:8080"]).toOption.map (fun l => (l.addr.isNone, l.port)) = some (true, 8080) ∧
    (parseListen [b!"[::1]:443", b!"ssl"]).toOption.map (fun l => (l.addr.isSome, l.port, l.ssl)) =
      some (true, 443, true) ∧
    (parseListen [b!"admin.internal:8080"]).toOption.isNone = true := by
  decide +kernel

/-! ## 2. Server choice in nginx's order (nginx: "How nginx processes a request", `server_name`) -/

theorem wildFold_lt (h : Bytes) (k : Nat) : ∀ (pre : List Server) (r : Option (Server × Nat)),
    (∀ b kb, r = some (b, kb) → kb < k) → (∀ x ∈ pre, wildScore h x < k) →
    ∀ b kb, pre.foldl (bestWildcard.wildStep h) r = some (b, kb) → kb < k
  | [], r, hr, _ => by simpa using hr
  | x :: xs, r, hr, hx => by
    simp only [List.foldl_cons]
    refine wildFold_lt h k xs _ ?_ (fun y hy => hx y (List.mem_cons_of_mem _ hy))
    intro b kb hb
    have hxk := hx x List.mem_cons_self
    unfold bestWildcard.wildStep at hb
    rcases r with _ | ⟨b0, kb0⟩
    · by_cases h0 : wildScore h x = 0
      · simp [h0] at hb
      · simp [h0] at hb
        obtain ⟨rfl, rfl⟩ := hb
        exact hxk
    · by_cases h0 : wildScore h x = 0
      · simp [h0] at hb
        obtain ⟨rfl, rfl⟩ := hb
        exact hr _ _ rfl
      · by_cases hlt : kb0 < wildScore h x
        · simp [h0, hlt] at hb
          obtain ⟨rfl, rfl⟩ := hb
          exact hxk
        · simp [h0, hlt] at hb
          obtain ⟨rfl, rfl⟩ := hb
          exact hr _ _ rfl

theorem wildFold_keep (h : Bytes) (s : Server) (k : Nat) : ∀ post : List Server,
    (∀ x ∈ post, wildScore h x ≤ k) → post.foldl (bestWildcard.wildStep h) (some (s, k)) = some (s, k)
  | [], _ => rfl
  | x :: xs, hx => by
    simp only [List.foldl_cons]
    have hstep : bestWildcard.wildStep h (some (s, k)) x = some (s, k) := by
      unfold bestWildcard.wildStep
      have hle := hx x List.mem_cons_self
      by_cases h0 : wildScore h x = 0
      · simp [h0]
      · have hn : ¬ k < wildScore h x := by omega
        simp [h0, hn]
    rw [hstep]
    exact wildFold_keep h s k xs (fun y hy => hx y (List.mem_cons_of_mem _ hy))

/-- **The first of the longest wildcards.** If `s` has a matching wildcard name, every candidate
before it a strictly shorter one and every candidate after it one at most as long, `bestWildcard`
picks `s`. Such an `s` is unique, so this determines the choice. -/
theorem bestWildcard_first (h : Bytes) (cands : List Server) (s : Server) (pre post : List Server)
    (hc : cands = pre ++ s :: post) (hpos : 0 < wildScore h s)
    (hpre : ∀ x ∈ pre, wildScore h x < wildScore h s)
    (hpost : ∀ x ∈ post, wildScore h x ≤ wildScore h s) :
    bestWildcard h cands = some s := by
  unfold bestWildcard
  rw [hc, List.foldl_append, List.foldl_cons]
  have hstep : bestWildcard.wildStep h (pre.foldl (bestWildcard.wildStep h) none) s =
      some (s, wildScore h s) := by
    have hlt := wildFold_lt h (wildScore h s) pre none (by simp) hpre
    generalize pre.foldl (bestWildcard.wildStep h) none = r at hlt ⊢
    unfold bestWildcard.wildStep
    have h0 : wildScore h s ≠ 0 := by omega
    rcases r with _ | ⟨b0, kb0⟩
    · simp [h0]
    · have := hlt b0 kb0 rfl
      simp [h0, this]
  rw [hstep, wildFold_keep h s _ post hpost]
  rfl

/-- **Exact names first, in configuration order.** If some server on the port names the host
exactly, the chosen server is the first such server in the configuration. -/
theorem selectServer_exact_first (servers : List Server) (port : Nat) (h : Bytes)
    (hex : ∃ s ∈ serversOn servers port, h ∈ s.names) :
    selectServer servers port (some h) = (serversOn servers port).find? (·.names.contains h) := by
  obtain ⟨s, hs, hn⟩ := hex
  have hsome : ((serversOn servers port).find? (·.names.contains h)).isSome := by
    rw [List.find?_isSome]; exact ⟨s, hs, by simpa using hn⟩
  obtain ⟨s', hf⟩ := Option.isSome_iff_exists.mp hsome
  rw [hf]
  unfold selectServer
  simp only [Option.bind_some, hf]
  rfl

/-- **Then the longest wildcard, the first one on a tie.** If no server on the port names the host
exactly and `s` is the first candidate with the longest matching `*.dom`/`.dom` name, `s` is
chosen (kills a `selectServer` that skips the wildcard step). -/
theorem selectServer_wildcard_first (servers : List Server) (port : Nat) (h : Bytes) (s : Server)
    (pre post : List Server) (hno : ∀ x ∈ serversOn servers port, h ∉ x.names)
    (hc : serversOn servers port = pre ++ s :: post) (hpos : 0 < wildScore h s)
    (hpre : ∀ x ∈ pre, wildScore h x < wildScore h s)
    (hpost : ∀ x ∈ post, wildScore h x ≤ wildScore h s) :
    selectServer servers port (some h) = some s := by
  have hn : (serversOn servers port).find? (·.names.contains h) = none := by
    rw [List.find?_eq_none]; intro x hx hcx; exact hno x hx (by simpa using hcx)
  have hw := bestWildcard_first h _ s pre post hc hpos hpre hpost
  unfold selectServer
  simp only [Option.bind_some, hn, hw]
  rfl

/-- The reviewer's mutant `selS` (no wildcard step) sends `admin.example.com` to the first server;
`selectServer` sends it to `*.example.com`. `.example.com` takes `example.com` itself and its
subdomains, and an exact name beats it even when it comes first. -/
theorem vector_server_wildcard_step :
    let l80 : Listen := { addr := none, port := 80, default := false }
    let a : Server := { idx := 0, names := [b!"www.example.com"], listens := [l80] }
    let w : Server := { idx := 1, names := [b!"*.example.com"], listens := [l80] }
    let w2 : Server := { idx := 2, names := [b!".example.com"], listens := [l80] }
    (selectServer [a, w] 80 (some b!"admin.example.com")).map (·.idx) = some 1 ∧
    (selectServer [a, w2] 80 (some b!"admin.example.com")).map (·.idx) = some 2 ∧
    (selectServer [a, w2] 80 (some b!"example.com")).map (·.idx) = some 2 ∧
    (selectServer [w2, a] 80 (some b!"www.example.com")).map (·.idx) = some 0 := by
  decide +kernel

/-! ## 3. `Location` -/

/-- The shape of a `Location` that cannot send a browser to a host the configuration did not
write: only bytes a URL keeps, and either one leading `/` not followed by `/` or `\`, or
`scheme://` followed by a byte that starts a host, or no scheme and no leading `/` or `\`. -/
def LocShape (loc : Bytes) : Prop :=
  (∀ c ∈ loc, locByteOk c = true) ∧
  ((∃ rest, loc = 47 :: rest ∧ ∀ c, rest.head? = some c → isSlashB c = false) ∨
   (∃ s a rest, splitScheme loc = some (s, 47 :: 47 :: a :: rest) ∧ authEndB a = false) ∨
   (splitScheme loc = none ∧ ∀ c, loc.head? = some c → isSlashB c = false))

theorem mem_dropWhile_sub (p : UInt8 → Bool) : ∀ (r : Bytes) x, x ∈ r.dropWhile p → x ∈ r
  | [], x, h => by simp at h
  | y :: ys, x, h => by
    rw [List.dropWhile_cons] at h
    split at h
    · exact List.mem_cons_of_mem _ (mem_dropWhile_sub p ys x h)
    · exact h

theorem dropWhile_head_not (p : UInt8 → Bool) : ∀ (r : Bytes) c, (r.dropWhile p).head? = some c → p c = false
  | [], c, h => by simp at h
  | x :: xs, c, h => by
    rw [List.dropWhile_cons] at h
    split at h
    · exact dropWhile_head_not p xs c h
    · rename_i hx
      simp only [List.head?_cons, Option.some.injEq] at h
      subst h
      simpa using hx

theorem splitScheme_alpha (b s r : Bytes) (h : splitScheme b = some (s, r)) :
    ∃ c rest, b = c :: rest ∧ isAlpha c = true := by
  unfold splitScheme at h
  split at h
  · rename_i hc
    cases b with
    | nil => simp at hc
    | cons c rest => exact ⟨c, rest, rfl, by simp at hc; exact hc.1⟩
  · cases h

theorem splitScheme_none_of (b : Bytes) (hb : ∀ c, b.head? = some c → isAlpha c = false) :
    splitScheme b = none := by
  cases hs : splitScheme b with
  | none => rfl
  | some p =>
    obtain ⟨c, rest, rfl, ha⟩ := splitScheme_alpha b p.1 p.2 hs
    have := hb c rfl
    rw [ha] at this; cases this

theorem splitScheme_sub (b s r : Bytes) (h : splitScheme b = some (s, r)) : ∀ x ∈ r, x ∈ b := by
  unfold splitScheme at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨_, rfl⟩ := h
    intro x hx
    cases hd : b.dropWhile schemeByte with
    | nil => rw [hd] at hx; simp at hx
    | cons y ys =>
      rw [hd] at hx
      simp only [List.drop_succ_cons, List.drop_zero] at hx
      exact mem_dropWhile_sub _ _ _ (by rw [hd]; exact List.mem_cons_of_mem _ hx)
  · cases h

theorem hasAuthority_iff (r : Bytes) (h : hasAuthority r = true) :
    ∃ a rest, r = 47 :: 47 :: a :: rest ∧ authEndB a = false ∧ a ≠ 58 ∧ a ≠ 64 := by
  match r, h with
  | x :: y :: a :: rest, h =>
    simp only [hasAuthority, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_eq_eq_not,
      Bool.not_true, bne_iff_ne, ne_eq] at h
    obtain ⟨⟨⟨⟨rfl, rfl⟩, ha⟩, h58⟩, h64⟩ := h
    exact ⟨a, rest, rfl, ha, h58, h64⟩

theorem locEncode_append (a b : Bytes) : locEncode (a ++ b) = locEncode a ++ locEncode b := by
  simp [locEncode, List.flatMap_append]

theorem locEncode_cons_ok (c : UInt8) (r : Bytes) (h : locByteOk c = true) :
    locEncode (c :: r) = c :: locEncode r := by
  simp [locEncode, List.flatMap_cons, h]

theorem locEncode_id (a : Bytes) (h : ∀ x ∈ a, locByteOk x = true) : locEncode a = a := by
  induction a with
  | nil => rfl
  | cons c a ih =>
    rw [locEncode_cons_ok c a (h c List.mem_cons_self), ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

theorem hexUpper_locOk (c : UInt8) :
    locByteOk (hexUpper (c.toNat / 16)) = true ∧ locByteOk (hexUpper (c.toNat % 16)) = true ∧
    authBad (hexUpper (c.toNat / 16)) = false ∧ authBad (hexUpper (c.toNat % 16)) = false :=
  u8_forall_rfc (P := fun c => locByteOk (hexUpper (c.toNat / 16)) = true ∧
    locByteOk (hexUpper (c.toNat % 16)) = true ∧ authBad (hexUpper (c.toNat / 16)) = false ∧
    authBad (hexUpper (c.toNat % 16)) = false) (by decide +kernel) c

/-- **`locEncode` gives only bytes a URL carries.** -/
theorem locEncode_ok (a : Bytes) : ∀ x ∈ locEncode a, locByteOk x = true := by
  intro x hx
  unfold locEncode at hx
  obtain ⟨c, _, hc⟩ := List.mem_flatMap.mp hx
  have hh := hexUpper_locOk c
  split at hc
  · rename_i hb
    simp only [List.mem_singleton] at hc
    subst hc; exact hb
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · decide
    · exact hh.1
    · exact hh.2.1

/-- `locEncode` adds no byte that would end an authority or start userinfo. -/
theorem locEncode_authOk (a : Bytes) (h : ∀ x ∈ a, authBad x = false) :
    ∀ x ∈ locEncode a, authBad x = false := by
  intro x hx
  unfold locEncode at hx
  obtain ⟨c, hca, hc⟩ := List.mem_flatMap.mp hx
  have hh := hexUpper_locOk c
  split at hc
  · simp only [List.mem_singleton] at hc
    subst hc; exact h x hca
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · decide
    · exact hh.2.2.1
    · exact hh.2.2.2

/-- **Every `Location` routing builds has a safe shape.** For every flag and every expanded text,
`redirectLocation` keeps only bytes a URL keeps, and gives a path with exactly one leading `/`
(not followed by `/` or `\`), or `scheme://` with a non-empty host, or a relative path without a
scheme and without a leading `/` or `\`. A value with a scheme is only ever the input itself
(with bytes a URL cannot carry percent-encoded), and only when the configured text may be absolute
(`abs`). -/
theorem redirectLocation_shape (abs : Bool) (e : Bytes) :
    LocShape (redirectLocation abs e) ∧
    (∀ s r, splitScheme (redirectLocation abs e) = some (s, r) →
      abs = true ∧ redirectLocation abs e = locEncode e) := by
  have hok : ∀ x ∈ locEncode e, locByteOk x = true := locEncode_ok e
  unfold redirectLocation
  generalize locEncode e = f at hok ⊢
  have hslash : ∀ rest : Bytes, (∀ x ∈ rest, locByteOk x = true) →
      LocShape (47 :: rest.dropWhile isSlashB) ∧
      ∀ s r, splitScheme (47 :: rest.dropWhile isSlashB) ≠ some (s, r) := by
    intro rest hr
    have hns : splitScheme (47 :: rest.dropWhile isSlashB) = none :=
      splitScheme_none_of _ (by intro c hc; simp at hc; subst hc; decide)
    refine ⟨⟨?_, Or.inl ⟨_, rfl, dropWhile_head_not _ _⟩⟩, fun s r h => by rw [hns] at h; cases h⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · decide
    · exact hr x (mem_dropWhile_sub _ _ _ hx)
  rcases f with _ | ⟨c, rest⟩
  · refine ⟨⟨by simp, Or.inr (Or.inr ⟨splitScheme_none_of _ (by simp), by simp⟩)⟩, ?_⟩
    intro s r h
    rw [splitScheme_none_of _ (by simp)] at h
    cases h
  · dsimp only
    by_cases hc : isSlashB c = true
    · rw [if_pos hc]
      obtain ⟨h1, h2⟩ := hslash rest (fun x hx => hok x (List.mem_cons_of_mem _ hx))
      exact ⟨h1, fun s r h => absurd h (h2 s r)⟩
    · rw [if_neg hc]
      cases hs : splitScheme (c :: rest) with
      | none =>
        dsimp only
        refine ⟨⟨hok, Or.inr (Or.inr ⟨hs, ?_⟩)⟩, fun s r h => by rw [hs] at h; cases h⟩
        intro x hx
        simp only [List.head?_cons, Option.some.injEq] at hx
        subst hx
        simpa using hc
      | some p =>
        obtain ⟨s, r⟩ := p
        dsimp only
        by_cases ha : (abs && hasAuthority r) = true
        · rw [if_pos ha]
          simp only [Bool.and_eq_true] at ha
          obtain ⟨a, rest', hr, haa, _, _⟩ := hasAuthority_iff r ha.2
          exact ⟨⟨hok, Or.inr (Or.inl ⟨s, a, rest', hr ▸ hs, haa⟩)⟩, fun _ _ _ => ⟨ha.1, rfl⟩⟩
        · rw [if_neg ha]
          obtain ⟨h1, h2⟩ := hslash r (fun x hx => hok x (splitScheme_sub _ s r hs x hx))
          exact ⟨h1, fun s r h => absurd h (h2 s r)⟩

/-- `redirectTarget` is `redirectLocation` of something (with `abs` only for a text that writes
`scheme://`). -/
theorem redirectTarget_form (v : Vars) (t : Bytes) :
    ∃ abs e, redirectTarget v t = redirectLocation abs e ∧ (abs = true → (schemePrefix t).isSome = true) := by
  unfold redirectTarget
  split
  · rename_i h; exact ⟨_, _, rfl, fun _ => by rw [h]; rfl⟩
  · exact ⟨_, _, rfl, fun h => by cases h⟩

/-- `redirectTarget`: the shape of `redirectLocation`, and a scheme only when the configured text
writes `scheme://` (or `$scheme://`). -/
theorem redirectTarget_shape (v : Vars) (t : Bytes) :
    LocShape (redirectTarget v t) ∧
    (∀ s r, splitScheme (redirectTarget v t) = some (s, r) → (schemePrefix t).isSome = true) := by
  obtain ⟨abs, e, he, ha⟩ := redirectTarget_form v t
  rw [he]
  exact ⟨(redirectLocation_shape abs e).1, fun s r h => ha ((redirectLocation_shape abs e).2 s r h).1⟩

theorem schemeByte_ok (c : UInt8) (h : schemeByte c = true) : c ≠ 36 ∧ locByteOk c = true ∧
    isSlashB c = false ∧ c ≠ 58 :=
  u8_forall_rfc (P := fun c => schemeByte c = true → c ≠ 36 ∧ locByteOk c = true ∧
    isSlashB c = false ∧ c ≠ 58) (by decide +kernel) c h

theorem expandAux_append_plain (v : Vars) : ∀ (p r : Bytes) (k : Nat), 36 ∉ p → 0 < k →
    expandAux v (p.length + k) (p ++ r) = p ++ expandAux v k r
  | [], r, k, _, _ => by simp
  | c :: p, r, k, h, hk => by
    have hc : c ≠ 36 := fun e => h (e ▸ List.mem_cons_self)
    have ih := expandAux_append_plain v p r k (fun hm => h (List.mem_cons_of_mem _ hm)) hk
    have hlen : (c :: p).length + k = (p.length + k) + 1 := by simp; omega
    rw [hlen, List.cons_append, expandAux.eq_def]
    split
    · simp at *
    · simp at *
    · simp_all
    · simp_all
    · simp_all

/-- **A template's `$`-free start is copied as written**: `expand v (p ++ r) = p ++ expand v r`. -/
theorem expand_append_plain (v : Vars) (p r : Bytes) (h : 36 ∉ p) :
    expand v (p ++ r) = p ++ expand v r := by
  unfold expand
  have hlen : (p ++ r).length + 1 = p.length + (r.length + 1) := by simp; omega
  rw [hlen]
  exact expandAux_append_plain v p r (r.length + 1) h (by omega)

theorem takeWhile_scheme (s z : Bytes) (hs : ∀ c ∈ s, schemeByte c = true) :
    (s ++ 58 :: z).takeWhile schemeByte = s ∧ (s ++ 58 :: z).dropWhile schemeByte = 58 :: z := by
  induction s with
  | nil =>
    have h58 : schemeByte 58 = false := by decide
    exact ⟨by simp [List.takeWhile_cons, h58], by simp [List.dropWhile_cons, h58]⟩
  | cons c s ih =>
    have hc := hs c List.mem_cons_self
    obtain ⟨h1, h2⟩ := ih (fun x hx => hs x (List.mem_cons_of_mem _ hx))
    exact ⟨by simp [List.takeWhile_cons, hc, h1], by simp [List.dropWhile_cons, hc, h2]⟩

theorem splitScheme_lit (c : UInt8) (s z : Bytes) (hc : isAlpha c = true)
    (hs : ∀ x ∈ c :: s, schemeByte x = true) :
    splitScheme (c :: s ++ 58 :: z) = some (c :: s, z) := by
  obtain ⟨h1, h2⟩ := takeWhile_scheme (c :: s) z hs
  unfold splitScheme
  rw [h1, h2]
  simp [hc]

theorem authEnd_locOk (c : UInt8) (h : authEndB c = true) : locByteOk c = true ∧ isSlashB c = false ∨
    locByteOk c = true ∧ isSlashB c = true :=
  u8_forall_rfc (P := fun c => authEndB c = true → locByteOk c = true ∧ isSlashB c = false ∨
    locByteOk c = true ∧ isSlashB c = true) (by decide +kernel) c h

theorem authEnd_lit (c : UInt8) (h : authEndB c = true) : locByteOk c = true ∧ c ≠ 58 ∧ c ≠ 64 :=
  u8_forall_rfc (P := fun c => authEndB c = true → locByteOk c = true ∧ c ≠ 58 ∧ c ≠ 64)
    (by decide +kernel) c h

theorem hexUpper_authOk (c : UInt8) :
    authBad (hexUpper (c.toNat / 16)) = false ∧ authBad (hexUpper (c.toNat % 16)) = false ∧
    locByteOk (hexUpper (c.toNat / 16)) = true ∧ locByteOk (hexUpper (c.toNat % 16)) = true ∧
    hexUpper (c.toNat / 16) ≠ 58 ∧ hexUpper (c.toNat % 16) ≠ 58 :=
  u8_forall_rfc (P := fun c => authBad (hexUpper (c.toNat / 16)) = false ∧
    authBad (hexUpper (c.toNat % 16)) = false ∧ locByteOk (hexUpper (c.toNat / 16)) = true ∧
    locByteOk (hexUpper (c.toNat % 16)) = true ∧ hexUpper (c.toNat / 16) ≠ 58 ∧
    hexUpper (c.toNat % 16) ≠ 58) (by decide +kernel) c

/-- **No `authBad` byte survives `authEncode`**: a value put into a redirect's authority can
neither end it (`/ \ ? #`) nor start userinfo (`@`). -/
theorem authEncode_ok (b : Bytes) : ∀ x ∈ authEncode b, authBad x = false := by
  intro x hx
  unfold authEncode at hx
  obtain ⟨c, _, hc⟩ := List.mem_flatMap.mp hx
  have hh := hexUpper_authOk c
  split at hc
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · decide
    · exact hh.1
    · exact hh.2.1
  · rename_i hb
    simp only [List.mem_singleton] at hc
    subst hc
    simpa using hb

theorem authEncode_id (b : Bytes) (h : ∀ x ∈ b, authBad x = false) : authEncode b = b := by
  induction b with
  | nil => rfl
  | cons c b ih =>
    have hc := h c List.mem_cons_self
    have := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [authEncode, List.flatMap_cons, hc] at this ⊢
    simp [this]

/-- What `pathStart` gives, with bytes a URL cannot carry percent-encoded, is empty or starts with
`/ \ ? #`. -/
theorem pathStart_enc_head (e : Bytes) :
    ∀ x, (locEncode (pathStart e)).head? = some x → authEndB x = true := by
  intro x hx
  unfold pathStart at hx
  cases e with
  | nil => simp [locEncode] at hx
  | cons c rest =>
    dsimp only at hx
    split at hx
    · rename_i hc
      rw [locEncode_cons_ok c _ (authEnd_lit c hc).1] at hx
      simp only [List.head?_cons, Option.some.injEq] at hx
      subst hx; exact hc
    · rw [locEncode_cons_ok 47 _ (by decide)] at hx
      simp only [List.head?_cons, Option.some.injEq] at hx
      subst hx; decide

/-- If `redirectLocation true e` has a scheme, it is `e` with bytes a URL cannot carry
percent-encoded, and what follows the scheme passes `hasAuthority`. -/
theorem redirectLocation_scheme (e s r : Bytes) (h : splitScheme (redirectLocation true e) = some (s, r)) :
    splitScheme (locEncode e) = some (s, r) ∧ hasAuthority r = true := by
  unfold redirectLocation at h
  generalize locEncode e = f at h ⊢
  rcases f with _ | ⟨c, rest⟩
  · simp [splitScheme] at h
  · dsimp only at h
    by_cases hc : isSlashB c = true
    · rw [if_pos hc, splitScheme_none_of _ (by intro c hc; simp at hc; subst hc; decide)] at h
      cases h
    · rw [if_neg hc] at h
      cases hs : splitScheme (c :: rest) with
      | none => rw [hs] at h; dsimp only at h; rw [hs] at h; cases h
      | some p =>
        obtain ⟨s', r'⟩ := p
        rw [hs] at h
        dsimp only at h
        by_cases ha : (true && hasAuthority r') = true
        · rw [if_pos ha, hs] at h
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨rfl, by simpa using ha⟩
        · rw [if_neg ha, splitScheme_none_of _ (by intro c hc; simp at hc; subst hc; decide)] at h
          cases h

theorem schemePrefix_some (t s rest : Bytes) (h : schemePrefix t = some (some s, rest)) :
    splitScheme t = some (s, 47 :: 47 :: rest) := by
  unfold schemePrefix at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · rename_i s' rest' hs
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact hs
  · cases h

theorem mem_takeWhile_p (p : UInt8 → Bool) : ∀ (l : Bytes) x, x ∈ l.takeWhile p → p x = true
  | [], x, h => by simp at h
  | y :: ys, x, h => by
    rw [List.takeWhile_cons] at h
    by_cases hy : p y = true
    · rw [if_pos hy] at h
      rcases List.mem_cons.mp h with rfl | h
      · exact hy
      · exact mem_takeWhile_p p ys x h
    · rw [if_neg hy] at h; simp at h

theorem takeWhile_scheme_cons (c : UInt8) (b : Bytes) (hc : isAlpha c = true) :
    ∃ s0, (c :: b).takeWhile schemeByte = c :: s0 ∧ ∀ x ∈ c :: s0, schemeByte x = true := by
  have hsc : schemeByte c = true := by simp [schemeByte, hc]
  refine ⟨b.takeWhile schemeByte, by simp [List.takeWhile_cons, hsc], ?_⟩
  intro x hx
  rw [← show (c :: b).takeWhile schemeByte = c :: b.takeWhile schemeByte by
    simp [List.takeWhile_cons, hsc]] at hx
  exact mem_takeWhile_p _ _ x hx

/-- A scheme `splitScheme` finds is a letter followed by scheme bytes, and the text is the scheme,
`:` and the rest. -/
theorem splitScheme_parts (t s r : Bytes) (h : splitScheme t = some (s, r)) :
    ∃ c s0, s = c :: s0 ∧ isAlpha c = true ∧ (∀ x ∈ c :: s0, schemeByte x = true) ∧
      t = c :: s0 ++ 58 :: r := by
  obtain ⟨c, b, rfl, hc⟩ := splitScheme_alpha t s r h
  obtain ⟨s0, hs0, hall⟩ := takeWhile_scheme_cons c b hc
  unfold splitScheme at h
  split at h
  · rename_i hcond
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨c, s0, hs0, hc, hall, ?_⟩
    simp only [Bool.and_eq_true, beq_iff_eq] at hcond
    have hd := hcond.2
    have htd : (c :: b).takeWhile schemeByte ++ (c :: b).dropWhile schemeByte = c :: b :=
      List.takeWhile_append_dropWhile
    cases hdw : (c :: b).dropWhile schemeByte with
    | nil => rw [hdw] at hd; cases hd
    | cons y ys =>
      rw [hdw] at hd
      simp only [List.head?_cons, Option.some.injEq] at hd
      subst hd
      rw [hdw, hs0] at htd
      simp only [List.drop_succ_cons, List.drop_zero]
      rw [← htd]
  · cases h

/-- **The `Location` of a redirect never carries userinfo, and its host is never empty.** For
every request and every configured text: if the `Location` is an absolute URL (`scheme:` …),
what follows the scheme is `//`, then a non-empty authority that does not start with `:` and has
no `@` and no `/ \ ? #`, then nothing or a path, query or fragment. (RFC 9110 §4.2.1, §4.2.2:
no empty host; §4.2.4: no userinfo.) -/
theorem redirectTarget_authority (v : Vars) (t s r : Bytes)
    (h : splitScheme (redirectTarget v t) = some (s, r)) :
    ∃ a rest, r = 47 :: 47 :: (a ++ rest) ∧ a ≠ [] ∧ a.head? ≠ some 58 ∧
      (∀ x ∈ a, authBad x = false) ∧ (∀ x, rest.head? = some x → authEndB x = true) := by
  unfold redirectTarget at h
  split at h
  · rename_i sch rest0 hp
    obtain ⟨hs, ha⟩ := redirectLocation_scheme _ s r h
    -- the scheme part is a letter followed by scheme bytes
    obtain ⟨c, s0, hP, hc, hall⟩ : ∃ c s0, sch.getD (schemeOf v) = c :: s0 ∧ isAlpha c = true ∧
        ∀ x ∈ c :: s0, schemeByte x = true := by
      cases sch with
      | none =>
        simp only [Option.getD_none]
        unfold schemeOf
        split
        · exact ⟨_, _, rfl, by decide, by decide⟩
        · exact ⟨_, _, rfl, by decide, by decide⟩
      | some s1 =>
        obtain ⟨c, s0, rfl, hc, hall, _⟩ :=
          splitScheme_parts t s1 _ (schemePrefix_some t s1 rest0 hp)
        exact ⟨c, s0, rfl, hc, hall⟩
    rw [hP] at hs
    have hPok : ∀ x ∈ c :: s0, locByteOk x = true := fun x hx => (schemeByte_ok x (hall x hx)).2.1
    generalize hA : authEncode (expand (redirectVars v) (authText rest0).1) = A at hs
    generalize hR : pathStart (expand (redirectVars v) (authText rest0).2) = R at hs
    have hAok : ∀ x ∈ locEncode A, authBad x = false := by
      rw [← hA]; exact locEncode_authOk _ (authEncode_ok _)
    have hRh : ∀ x, (locEncode R).head? = some x → authEndB x = true := by
      rw [← hR]; exact pathStart_enc_head _
    have h3 : locEncode (b!"://" : Bytes) = b!"://" := by decide
    have hf : locEncode (c :: s0 ++ b!"://" ++ A ++ R) =
        c :: s0 ++ 58 :: (b!"//" ++ locEncode A ++ locEncode R) := by
      rw [locEncode_append, locEncode_append, locEncode_append, locEncode_id _ hPok, h3]
      simp
    rw [hf, splitScheme_lit c s0 _ hc hall] at hs
    simp only [Option.some.injEq, Prod.mk.injEq] at hs
    obtain ⟨rfl, rfl⟩ := hs
    refine ⟨locEncode A, locEncode R, by simp, ?_, ?_, hAok, hRh⟩
    · intro he
      rw [he] at ha
      cases hr : locEncode R with
      | nil => rw [hr] at ha; simp [hasAuthority] at ha
      | cons y ys =>
        have := hRh y (by rw [hr]; rfl)
        rw [hr] at ha
        simp [hasAuthority, this] at ha
    · intro he
      cases hA' : locEncode A with
      | nil => rw [hA'] at he; cases he
      | cons y ys =>
        rw [hA'] at he ha
        simp only [List.head?_cons, Option.some.injEq] at he
        subst he
        simp [hasAuthority] at ha
  · exact absurd ((redirectLocation_shape false _).2 s r h).1 (by decide)

/-- A written scheme followed by `://`: `schemePrefix` finds it. -/
theorem schemePrefix_written (c : UInt8) (s z : Bytes) (hc : isAlpha c = true)
    (hs : ∀ x ∈ c :: s, schemeByte x = true) :
    schemePrefix (c :: s ++ 58 :: 47 :: 47 :: z) = some (some (c :: s), z) := by
  have hd36 : (36 : UInt8) ≠ c := fun e => (schemeByte_ok c (hs c List.mem_cons_self)).1 e.symm
  have h1 : isPrefixB b!"$scheme://" (c :: s ++ 58 :: 47 :: 47 :: z) = false := by
    show List.isPrefixOf (36 :: _) (c :: _) = false
    simp [List.isPrefixOf, hd36]
  have h2 : isPrefixB b!"${scheme}://" (c :: s ++ 58 :: 47 :: 47 :: z) = false := by
    show List.isPrefixOf (36 :: _) (c :: _) = false
    simp [List.isPrefixOf, hd36]
  unfold schemePrefix
  rw [if_neg (by rw [h1]; decide), if_neg (by rw [h2]; decide), splitScheme_lit c s _ hc hs]
  rfl

theorem takeWhile_append_stop (p : UInt8 → Bool) (a r : Bytes) (ha : ∀ x ∈ a, p x = true)
    (hr : ∀ x, r.head? = some x → p x = false) :
    (a ++ r).takeWhile p = a ∧ (a ++ r).dropWhile p = r := by
  induction a with
  | nil =>
    cases r with
    | nil => simp
    | cons y ys => have := hr y rfl; simp [List.takeWhile_cons, List.dropWhile_cons, this]
  | cons x a ih =>
    have hx := ha x List.mem_cons_self
    obtain ⟨h1, h2⟩ := ih (fun y hy => ha y (List.mem_cons_of_mem _ hy))
    simp [List.takeWhile_cons, List.dropWhile_cons, hx, h1, h2]

theorem leadingVar_plain (b : Bytes) (h : ∀ x, b.head? = some x → x ≠ 36) : leadingVar b = ([], b) := by
  unfold leadingVar
  split
  · exact absurd rfl (h 36 rfl)
  · exact absurd rfl (h 36 rfl)
  · rfl

theorem takeWhile_drop_self (p : UInt8 → Bool) (l : Bytes) :
    l.takeWhile p ++ l.drop (l.takeWhile p).length = l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    by_cases hx : p x = true
    · simp [List.takeWhile_cons, hx, ih]
    · simp [List.takeWhile_cons, hx]

theorem leadingVar_append (b : Bytes) : (leadingVar b).1 ++ (leadingVar b).2 = b := by
  unfold leadingVar
  split
  · rename_i rest
    dsimp only
    split
    · rename_i r hr
      have := takeWhile_drop_self isVarByte rest
      rw [hr] at this
      simp only [List.cons_append, List.append_assoc, List.singleton_append, List.nil_append]
      rw [this]
    · simp
  · rename_i rest _
    dsimp only
    split
    · simp
    · simp only [List.cons_append]
      rw [takeWhile_drop_self]
  · simp

theorem leadingVar_empty (b : Bytes) (h : (leadingVar b).1 = []) : (leadingVar b).2 = b := by
  have := leadingVar_append b
  rw [h] at this
  simpa using this

/-- **A host written in the configuration is the `Location`'s host, for every request.** If the
`return` text is `scheme://host` followed by anything `r` that does not continue the written
host (it is empty or starts with `/ \ ? #` or a variable: always so when `host` is the whole
written authority), with the scheme and the host written out (no `$`; the host non-empty, not
starting with `:`, without `/ \ ? # @` and without bytes a URL drops), the `Location` is
`scheme://host` followed by nothing or a path, query or fragment, whatever `r` expands to: a
variable right after the host (`https://example.com$args` with `?a` = `@evil.com/x`) cannot change
the host (it gets a `/` in front: `https://example.com/@evil.com/x`). -/
theorem redirectTarget_written_host (v : Vars) (c : UInt8) (s a r : Bytes)
    (hc : isAlpha c = true) (hs : ∀ x ∈ c :: s, schemeByte x = true)
    (ha : a ≠ []) (ha58 : a.head? ≠ some 58)
    (hac : ∀ x ∈ a, authBad x = false ∧ locByteOk x = true ∧ x ≠ 36)
    (hr : ∀ x, r.head? = some x → authEndB x = true ∨ x = 36) :
    ∃ rest, redirectTarget v (c :: s ++ b!"://" ++ a ++ r) = c :: s ++ b!"://" ++ a ++ rest ∧
      ∀ x, rest.head? = some x → authEndB x = true := by
  obtain ⟨a0, a', rfl⟩ := List.exists_cons_of_ne_nil ha
  have hd36 : c ≠ 36 := (schemeByte_ok c (hs c List.mem_cons_self)).1
  have hsp : schemePrefix (c :: s ++ b!"://" ++ (a0 :: a') ++ r) = some (some (c :: s), a0 :: a' ++ r) := by
    rw [show c :: s ++ b!"://" ++ (a0 :: a') ++ r = c :: s ++ 58 :: 47 :: 47 :: (a0 :: a' ++ r) by simp]
    exact schemePrefix_written c s _ hc hs
  have hlit : ∀ x ∈ a0 :: a', authLitByte x = true := by
    intro x hx
    have := hac x hx
    simp only [authLitByte, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, bne_iff_ne, ne_eq]
    refine ⟨?_, this.2.2⟩
    have h1 := this.1
    simp only [authBad, Bool.or_eq_false_iff] at h1
    exact h1.1
  have hrl : ∀ x, r.head? = some x → authLitByte x = false := by
    intro x hx
    rcases hr x hx with h | h
    · simp [authLitByte, h]
    · subst h; decide
  have hlv : leadingVar (a0 :: a' ++ r) = ([], a0 :: a' ++ r) :=
    leadingVar_plain _ (by intro x hx; simp at hx; subst hx; exact (hac a0 List.mem_cons_self).2.2)
  obtain ⟨ht1, ht2⟩ := takeWhile_append_stop authLitByte (a0 :: a') r hlit hrl
  have hat : authText (a0 :: a' ++ r) = (a0 :: a', r) := by
    unfold authText portAfterHost; rw [hlv]; simp only [List.nil_append, List.isEmpty_nil, ite_true]
    rw [ht1, ht2]
  have h36 : 36 ∉ a0 :: a' := fun hm => (hac 36 hm).2.2 rfl
  unfold redirectTarget
  rw [hsp]
  dsimp only
  rw [hat]
  dsimp only
  rw [expand_plain (redirectVars v) _ h36, authEncode_id _ (fun x hx => (hac x hx).1)]
  generalize hR : pathStart (expand (redirectVars v) r) = R
  have hRh : ∀ x, (locEncode R).head? = some x → authEndB x = true := by
    rw [← hR]; exact pathStart_enc_head _
  have hpok : ∀ x ∈ c :: s ++ b!"://" ++ (a0 :: a'), locByteOk x = true := by
    intro x hm
    simp only [List.mem_append] at hm
    rcases hm with (hm | hm) | hm
    · exact (schemeByte_ok x (hs x hm)).2.1
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl <;> rfl
    · exact (hac x hm).2.1
  refine ⟨locEncode R, ?_, hRh⟩
  have hfil : locEncode (c :: s ++ b!"://" ++ (a0 :: a') ++ R) =
      c :: (s ++ 58 :: (b!"//" ++ (a0 :: a') ++ locEncode R)) := by
    rw [locEncode_append, locEncode_id _ hpok]
    simp
  have hO : (some (c :: s)).getD (schemeOf v) = c :: s := rfl
  rw [hO]
  unfold redirectLocation
  rw [hfil]
  dsimp only
  have hcs : isSlashB c = false := (schemeByte_ok c (hs c List.mem_cons_self)).2.2.1
  rw [if_neg (by simp [hcs])]
  rw [show c :: (s ++ 58 :: (b!"//" ++ (a0 :: a') ++ locEncode R)) =
      c :: s ++ 58 :: (b!"//" ++ (a0 :: a') ++ locEncode R) by simp,
    splitScheme_lit c s _ hc hs]
  dsimp only
  have ha0 := hac a0 List.mem_cons_self
  have ha0' : authEndB a0 = false ∧ a0 ≠ 64 := by
    have h1 := ha0.1; simp only [authBad, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at h1
    exact ⟨h1.1, h1.2⟩
  have ha58' : a0 ≠ 58 := fun e => ha58 (by simp [e])
  have hau : hasAuthority (b!"//" ++ (a0 :: a') ++ locEncode R) = true := by
    simp [hasAuthority, ha0'.1, ha0'.2, ha58']
  rw [if_pos (by simp at hau ⊢; exact hau)]
  simp

/-- **`nginx -t` and the written host, together.** For a redirect text `nginx -t` accepts
(`redirectTextError` gives nothing) that writes `scheme://` with a written scheme and no variable
standing for the host, the `Location` for every request is `scheme://`, then exactly the
authority the text writes (`authText`), then nothing or a path, query or fragment. -/
theorem redirectTarget_accepted_host (v : Vars) (t s rest : Bytes) (he : redirectTextError t = none)
    (hp : schemePrefix t = some (some s, rest)) (hv : (leadingVar rest).1 = []) :
    ∃ loc, redirectTarget v t = s ++ b!"://" ++ (authText rest).1 ++ loc ∧
      ∀ x, loc.head? = some x → authEndB x = true := by
  obtain ⟨c, s0, rfl, hc, hall, ht⟩ := splitScheme_parts t s _ (schemePrefix_some t s rest hp)
  have hlv := leadingVar_empty rest hv
  have hat : authText rest = (rest.takeWhile authLitByte, rest.dropWhile authLitByte) := by
    unfold authText portAfterHost; rw [hv, hlv]; simp
  unfold redirectTextError at he
  rw [hp] at he
  dsimp only at he
  rw [hv, hlv] at he
  simp only [List.isEmpty_nil, Bool.not_true, Bool.false_and, Bool.false_eq_true, if_false,
    Bool.true_and] at he
  generalize hA : rest.takeWhile authLitByte = A at he
  split at he
  · cases he
  rename_i hne
  split at he
  · cases he
  rename_i hok
  split at he
  · cases he
  rename_i h64
  have hA_ne : A ≠ [] := by intro e; apply hne; simp [e]
  have hA58 : A.head? ≠ some 58 := by intro e; apply hne; simp [e]
  have hall' : ∀ x ∈ A, locByteOk x = true := by simpa [List.all_eq_true] using hok
  have hAok : ∀ x ∈ A, authBad x = false ∧ locByteOk x = true ∧ x ≠ 36 := by
    intro x hx
    have hl : authLitByte x = true := mem_takeWhile_p authLitByte rest x (hA ▸ hx)
    have hx64 : x ≠ 64 := fun e => h64 (by subst e; simpa using hx)
    simp only [authLitByte, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, bne_iff_ne,
      ne_eq] at hl
    refine ⟨by simp [authBad, hl.1, hx64], hall' x hx, hl.2⟩
  have hr : ∀ x, (rest.dropWhile authLitByte).head? = some x → authEndB x = true ∨ x = 36 := by
    intro x hx
    have := dropWhile_head_not authLitByte rest x hx
    simp only [authLitByte, Bool.and_eq_false_iff, Bool.not_eq_eq_eq_not, Bool.not_false,
      bne_eq_false_iff_eq] at this
    exact this
  have htw : (authText rest).1 = A := by rw [hat]; exact hA
  have hsplit : rest = A ++ rest.dropWhile authLitByte := by
    rw [← hA]; exact List.takeWhile_append_dropWhile.symm
  generalize hR : rest.dropWhile authLitByte = R at hsplit hr
  obtain ⟨loc, hloc, hh⟩ := redirectTarget_written_host v c s0 A R hc hall hA_ne hA58 hAok hr
  refine ⟨loc, ?_, hh⟩
  have ht' : t = c :: s0 ++ b!"://" ++ A ++ R := by rw [ht, hsplit]; simp
  rw [htw, ht', hloc]

theorem percentEncode_locOk (b : Bytes) : ∀ c ∈ percentEncode b, locByteOk c = true := by
  intro c hc
  exact u8_forall_rfc (P := fun c => (pathSafeByte c = true ∨ c = 37 ∨ isAlpha c = true ∨
    isDigit c = true) → locByteOk c = true) (by decide +kernel) c (percentEncode_byte_ok b c hc)

theorem pathSafe_notSlash (c : UInt8) (h : pathSafeByte c = true) (h47 : c ≠ 47) :
    isSlashB c = false := by
  have := u8_forall_rfc (P := fun c => pathSafeByte c = true → c = 47 ∨ isSlashB c = false)
    (by decide +kernel) c h
  rcases this with e | e
  · exact absurd e h47
  · exact e

theorem redirectLocation_path (y : UInt8) (W : Bytes) (hy : isSlashB y = false)
    (hok : ∀ c ∈ 47 :: y :: W, locByteOk c = true) :
    redirectLocation false (47 :: y :: W) = 47 :: y :: W := by
  unfold redirectLocation
  rw [locEncode_id _ hok]
  dsimp only
  rw [if_pos (show isSlashB 47 = true by decide), List.dropWhile_cons, if_neg (by simp [hy])]

/-- **The directory redirect is unchanged by the sanitising.** For a path whose first segment is
non-empty and has no `/` (every path `normalizePath` gives except `/` itself) and a query of
bytes a URL keeps, `dirRedirect` is the percent-encoded path plus `/` plus the query, as before:
`redirectLocation` only ever changes a value that is not already a clean path. -/
theorem dirRedirect_plain (np : NPath) (q : Option Bytes) (s : Bytes) (rest : List Bytes)
    (hs : np.segs = s :: rest) (hne : s ≠ []) (h47 : 47 ∉ s)
    (hq : ∀ b, q = some b → ∀ c ∈ b, locByteOk c = true) :
    dirRedirect np q = withQuery (percentEncode (np.uri ++ [47])) q := by
  obtain ⟨x, s', rfl⟩ := List.exists_cons_of_ne_nil hne
  have hx : x ≠ 47 := fun e => h47 (e ▸ List.mem_cons_self)
  obtain ⟨T, hT⟩ : ∃ T, np.uri ++ [47] = 47 :: x :: T := by
    rcases np with ⟨segs, dir⟩
    simp only at hs
    subst hs
    exact ⟨_, rfl⟩
  unfold dirRedirect
  rw [hT]
  have hpe : percentEncode (47 :: x :: T) = 47 :: percentEncode (x :: T) := by
    rw [percentEncode, if_pos (show pathSafeByte 47 = true by decide)]
  obtain ⟨y, W, hW, hy⟩ : ∃ y W, percentEncode (x :: T) = y :: W ∧ isSlashB y = false := by
    by_cases hpx : pathSafeByte x = true
    · exact ⟨x, _, by rw [percentEncode, if_pos hpx], pathSafe_notSlash x hpx hx⟩
    · exact ⟨37, _, by rw [percentEncode, if_neg hpx], by decide⟩
  have hok : ∀ c ∈ 47 :: y :: W, locByteOk c = true := by
    rw [← hW, ← hpe]; exact percentEncode_locOk _
  rw [hpe, hW]
  cases q with
  | none => exact redirectLocation_path y W hy hok
  | some b =>
    show redirectLocation false ((47 :: y :: W) ++ [63] ++ b) = (47 :: y :: W) ++ [63] ++ b
    have e : (47 :: y :: W) ++ [63] ++ b = 47 :: y :: (W ++ [63] ++ b) := by simp
    rw [e]
    apply redirectLocation_path _ _ hy
    intro c hc
    rw [← e] at hc
    rcases List.mem_append.mp hc with h1 | h1
    · rcases List.mem_append.mp h1 with h2 | h2
      · exact hok c h2
      · simp only [List.mem_singleton] at h2; subst h2; decide
    · exact hq b rfl c h1

/-- **The reviewer's open redirects (D2), closed.** `return 302 $request_uri;` for
`GET //evil.com/`, `GET /\evil.com/` and `GET /<TAB>/evil.com/` sends a path on this server
(the tab percent-encoded);
`return 301 https://$server_name$request_uri;` in a server without a name gives no host (and
`nginx -t` refuses it: `elabConfig_redirect_host`); with a name it keeps that name as the host. A
text that starts with a client's value (`$args`) never gives an absolute URL. The re-review's
`return 302 https://example.com$args;` with `?@evil.com/x` (or `?.evil.com/x`) keeps the host
`example.com`; a `$host` with `@` cannot make userinfo; written userinfo is encoded (and refused by
`nginx -t`); an empty host (`http://:80/x`) gives a path. -/
theorem vector_open_redirect :
    redirectTarget { (default : Vars) with requestUri := b!"//evil.com/" } b!"$request_uri" =
      b!"/evil.com/" ∧
    redirectTarget { (default : Vars) with requestUri := b!"/\\evil.com/" } b!"$request_uri" =
      b!"/evil.com/" ∧
    redirectTarget { (default : Vars) with requestUri := [47, 9, 47] ++ b!"evil.com/" } b!"$request_uri" =
      b!"/%09/evil.com/" ∧
    redirectTarget { (default : Vars) with requestUri := b!"//evil.com/x" }
      b!"https://$server_name$request_uri" = b!"/evil.com/x" ∧
    redirectTarget { (default : Vars) with requestUri := b!"//evil.com/x", serverName := b!"www.example" }
      b!"https://$server_name$request_uri" = b!"https://www.example//evil.com/x" ∧
    redirectTarget { (default : Vars) with args := b!"https://evil.com/" } b!"$args" =
      b!"/evil.com/" ∧
    redirectTarget { (default : Vars) with scheme := b!"https", host := b!"a.example", requestUri := b!"/x" }
      b!"$scheme://$host$request_uri" = b!"https://a.example/x" ∧
    redirectTarget default b!"/new/path?x=1" = b!"/new/path?x=1" ∧
    redirectTarget { (default : Vars) with args := b!"@evil.com/x" } b!"https://example.com$args" =
      b!"https://example.com/@evil.com/x" ∧
    redirectTarget { (default : Vars) with args := b!".evil.com/x" } b!"https://example.com$args" =
      b!"https://example.com/.evil.com/x" ∧
    redirectTarget { (default : Vars) with host := b!"a@b" } b!"https://$host/x" = b!"https://a%40b/x" ∧
    redirectTarget default b!"https://u:p@h/" = b!"https://u:p%40h/" ∧
    redirectTarget default b!"http://:80/x" = b!"/:80/x" := by
  decide +kernel

/-- **A redirect names the resource its variables name (re-review, New issue 8).** Bytes a URL
cannot carry are percent-encoded instead of dropped (`/my file` stays `/my%20file`, not
`/myfile`), and in the decoded `$uri` (and the regex captures) `%`, `?`, `#` and `\` are
percent-encoded too, so `GET /a%3Fb` with `return 302 $uri;` is sent to `/a%3Fb`, not to `/a` with
the query `b`, and `GET /a%2541` to `/a%2541`, not `/a%41` (`/aA`). `$request_uri` is passed on
as the client sent it. -/
theorem vector_redirect_encoded :
    redirectTarget { (default : Vars) with uri := b!"/my file" } b!"$uri" = b!"/my%20file" ∧
    redirectTarget { (default : Vars) with uri := b!"/a?b" } b!"$uri" = b!"/a%3Fb" ∧
    redirectTarget { (default : Vars) with uri := b!"/a%41" } b!"$uri" = b!"/a%2541" ∧
    redirectTarget { (default : Vars) with uri := b!"/a#b" } b!"$uri" = b!"/a%23b" ∧
    redirectTarget { (default : Vars) with uri := b!"/a\\b" } b!"$uri" = b!"/a%5Cb" ∧
    redirectTarget { (default : Vars) with uri := [47, 97, 1, 98] } b!"$uri" = b!"/a%01b" ∧
    redirectTarget { (default : Vars) with uri := b!"/a b" } b!"/login?next=$uri" =
      b!"/login?next=/a%20b" ∧
    redirectTarget { (default : Vars) with requestUri := b!"/a%20b?x" } b!"$request_uri" =
      b!"/a%20b?x" ∧
    redirectTarget { (default : Vars) with headers := [(b!"x-t", b!"a b")] } b!"/q?h=$http_x_t" =
      b!"/q?h=a%20b" := by
  decide +kernel

/-! ### Every `Location` the server sends -/

theorem errorExtra_names (eff : Settings) (code : Nat) :
    ∀ fld ∈ errorExtraHeaders eff code, wireName fld.1 ≠ b!"location" := by
  intro fld hf
  unfold errorExtraHeaders at hf
  rcases List.mem_append.mp hf with h1 | h1
  · split at h1
    · unfold authChallenge at h1
      split at h1
      · simp only [List.mem_singleton] at h1; subst h1
        exact (by decide : wireName b!"WWW-Authenticate" ≠ b!"location")
      · simp at h1
    · simp at h1
  · split at h1
    · simp only [List.mem_singleton] at h1; subst h1
      exact (by decide : wireName b!"Allow" ≠ b!"location")
    · simp at h1

theorem allowFor_names (code : Nat) : ∀ fld ∈ allowFor code, wireName fld.1 ≠ b!"location" := by
  intro fld hf
  unfold allowFor at hf
  split at hf
  · simp only [List.mem_singleton] at hf; subst hf
    exact (by decide : wireName b!"Allow" ≠ b!"location")
  · simp at hf

theorem addFor_mem (adds : List (Bytes × Bytes)) (code : Nat) :
    ∀ fld ∈ addFor adds code, fld ∈ adds := by
  intro fld hf
  unfold addFor at hf
  split at hf
  · exact hf
  · simp at hf

/-- The `Location` fields (by wire name) of an in-memory answer or a listing satisfy `P`. -/
def _root_.LeanNginx.Final.Locs (P : Bytes × Bytes → Prop) : Final → Prop
  | .simple _ _ _ ex => ∀ fld ∈ ex, wireName fld.1 = b!"location" → P fld
  | .listing _ _ _ ex => ∀ fld ∈ ex, wireName fld.1 = b!"location" → P fld
  | _ => True

/-- A configuration literal of server `sv`: some location's `error_page` URL or `add_header`
entry (an operator's own text, sent as written). -/
def CfgLoc (h : HttpConf) (sv : Server) (fld : Bytes × Bytes) : Prop :=
  ∃ np : NPath,
    (∃ k, ((effective h sv ((selectLocation sv.locations np.uri).getD defaultLocation)).errorPages.getD
      []).lookup k = some fld.2) ∨
    fld ∈ (effective h sv ((selectLocation sv.locations np.uri).getD defaultLocation)).addHeaders.getD []

/-- What a `Location` field of a hop's answer may be. -/
def HopLoc (c : ServeCtx) (fld : Bytes × Bytes) : Prop :=
  (∃ abs e, fld.2 = redirectLocation abs e) ∨ CfgLoc c.h c.sv fld

/-- The pending error's extra headers carry no `Location`. -/
def NoLocErr (e : Option (Nat × List (Bytes × Bytes))) : Prop :=
  ∀ code ex, e = some (code, ex) → ∀ fld ∈ ex, wireName fld.1 ≠ b!"location"

theorem hop_redirect (c : ServeCtx) (o : Bytes → Option Kind) (np : NPath) (q : Option Bytes)
    (m : Bytes) (code : Nat) (loc : Bytes) (hr : (c.hop np q m).run o = .redirect code loc) :
    ∃ abs e, loc = redirectLocation abs e := by
  unfold ServeCtx.hop at hr
  rcases routeAuth_cases c.h c.sv { c.req with method := m, query := q } (c.vars np q m) np c.users
    c.authz with h3 | h1 | hrt
  · rw [h3] at hr; simp [Step.run] at hr
  · rw [h1] at hr; simp [Step.run] at hr
  · rw [hrt] at hr
    rcases route_redirect_origin _ _ _ _ _ o code loc hr with ⟨t, _, _, hl⟩ | ⟨_, _, _, hl⟩
    · obtain ⟨abs, e, he, _⟩ := redirectTarget_form (c.vars np q m) t
      exact ⟨abs, e, hl.trans he⟩
    · exact ⟨_, _, hl⟩

theorem locs_simple {P : Bytes × Bytes → Prop} {code : Nat} {ct body : Bytes}
    {ex : List (Bytes × Bytes)} (h : ∀ fld ∈ ex, wireName fld.1 = b!"location" → P fld) :
    (Final.simple code ct body ex).Locs P := h

theorem locs_listing {P : Bytes × Bytes → Prop} {dir uri : Bytes} {code : Nat}
    {ex : List (Bytes × Bytes)} (h : ∀ fld ∈ ex, wireName fld.1 = b!"location" → P fld) :
    (Final.listing dir uri code ex).Locs P := h

theorem locs_errorFinal {P : Bytes × Bytes → Prop} (hc : HttpConf) (code : Nat)
    {ex : List (Bytes × Bytes)} (h : ∀ fld ∈ ex, wireName fld.1 = b!"location" → P fld) :
    (errorFinal hc code ex).Locs P := h

theorem hopOf_final_locs (c : ServeCtx) (np : NPath) (q : Option Bytes) (m : Bytes)
    (e : Option (Nat × List (Bytes × Bytes))) (a : Action) (f : Final) (hi : NoLocErr e)
    (ha : ∀ code loc, a = .redirect code loc → ∃ abs e', loc = redirectLocation abs e')
    (h : hopOf c np q m e a = .final f) : f.Locs (HopLoc c) := by
  have hcfg : ∀ fld, fld ∈ (c.eff np).addHeaders.getD [] → HopLoc c fld :=
    fun fld hf => Or.inr ⟨np, Or.inr hf⟩
  have herr : ∀ code, ∀ fld ∈ errorExtraHeaders (c.eff np) code ++
      addFor ((c.eff np).addHeaders.getD []) code, wireName fld.1 = b!"location" → HopLoc c fld := by
    intro code fld hf hw
    rcases List.mem_append.mp hf with h1 | h1
    · exact absurd hw (errorExtra_names _ _ fld h1)
    · exact hcfg fld (addFor_mem _ _ fld h1)
  cases a with
  | internal np' q' => simp [hopOf] at h
  | error code =>
    unfold hopOf at h
    dsimp only at h
    split at h
    · rename_i page hpage
      split at h
      · simp only [Hop.final.injEq] at h
        subst h
        refine locs_simple fun fld hf _ => ?_
        simp only [List.mem_singleton] at hf
        subst hf
        exact Or.inr ⟨np, Or.inl ⟨code, hpage⟩⟩
      · split at h
        · cases h
        · simp only [Hop.final.injEq] at h
          subst h
          exact locs_errorFinal _ _ (herr code)
    · rename_i orig ex
      simp only [Hop.final.injEq] at h
      subst h
      exact locs_errorFinal _ _ fun fld hf hw => absurd hw (hi orig ex rfl fld hf)
    · simp only [Hop.final.injEq] at h
      subst h
      exact locs_errorFinal _ _ (herr code)
  | file p s mt =>
    simp only [hopOf, Hop.final.injEq] at h
    subst h; trivial
  | autoindex dir =>
    simp only [hopOf] at h
    split at h
    · simp only [Hop.final.injEq] at h
      subst h
      exact locs_listing fun fld hf _ => hcfg fld (addFor_mem _ _ fld hf)
    · rename_i code ex
      simp only [Hop.final.injEq] at h
      subst h
      exact locs_listing fun fld hf hw => absurd hw (hi code ex rfl fld hf)
  | redirect code loc =>
    simp only [hopOf, Hop.final.injEq] at h
    subst h
    refine locs_simple fun fld hf hw => ?_
    rcases List.mem_cons.mp hf with rfl | h1
    · exact Or.inl (ha code loc rfl)
    · rcases List.mem_append.mp h1 with h2 | h2
      · exact absurd hw (allowFor_names _ fld h2)
      · exact hcfg fld (addFor_mem _ _ fld h2)
  | text code t =>
    simp only [hopOf, Hop.final.injEq] at h
    subst h
    refine locs_simple fun fld hf hw => ?_
    rcases List.mem_append.mp hf with h2 | h2
    · exact absurd hw (allowFor_names _ fld h2)
    · exact hcfg fld (addFor_mem _ _ fld h2)
  | close =>
    simp only [hopOf, Hop.final.injEq] at h
    subst h; trivial
  | proxy up t =>
    simp only [hopOf, Hop.final.injEq] at h
    subst h; trivial

theorem hopOf_again_noLoc (c : ServeCtx) (np : NPath) (q : Option Bytes) (m : Bytes)
    (e : Option (Nat × List (Bytes × Bytes))) (a : Action) (np' : NPath) (q' : Option Bytes)
    (m' : Bytes) (e' : Option (Nat × List (Bytes × Bytes))) (hi : NoLocErr e)
    (h : hopOf c np q m e a = .again np' q' m' e') : NoLocErr e' := by
  cases a with
  | internal n qq =>
    simp only [hopOf, Hop.again.injEq] at h
    obtain ⟨_, _, _, rfl⟩ := h
    exact hi
  | error code =>
    unfold hopOf at h
    dsimp only at h
    split at h
    · split at h
      · cases h
      · split at h
        · simp only [Hop.again.injEq] at h
          obtain ⟨_, _, _, rfl⟩ := h
          intro code' ex' he fld hf
          simp only [Option.some.injEq, Prod.mk.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          exact errorExtra_names _ _ fld hf
        · cases h
    · cases h
    · cases h
  | file p s mt => simp [hopOf] at h
  | autoindex dir => simp only [hopOf] at h; split at h <;> cases h
  | redirect code loc => simp [hopOf] at h
  | text code t => simp [hopOf] at h
  | close => simp [hopOf] at h
  | proxy up t => simp [hopOf] at h

theorem serveLoop_locs (c : ServeCtx) (o : Bytes → Option Kind) :
    ∀ fuel np q m e, NoLocErr e → ((serveLoop c fuel np q m e).run o).Locs (HopLoc c)
  | 0, np, q, m, e, _ => True.intro
  | fuel + 1, np, q, m, e, hi => by
    simp only [serveLoop]
    split
    · exact True.intro
    rw [run_andThen]
    generalize hb : (c.hopAt np q m (fuel + 1)).run o = b
    split
    · rename_i f hf
      exact hopOf_final_locs c np q m e b f hi
        (fun code loc hr => by
          rcases hopAt_cases c np q m (fuel + 1) with ⟨code', he⟩ | he
          · rw [he] at hb; simp only [Step.run] at hb; subst hb; cases hr
          · rw [he] at hb; exact hop_redirect c o np q m code loc (hb.trans hr)) hf
    · rename_i np' q' m' e' hf
      exact serveLoop_locs c o fuel np' q' m' e' (hopOf_again_noLoc c np q m e b np' q' m' e' hi hf)

theorem locs_mono (P Q : Bytes × Bytes → Prop) (hPQ : ∀ fld, P fld → Q fld) :
    ∀ f : Final, f.Locs P → f.Locs Q
  | .simple _ _ _ ex, h => fun fld hf hw => hPQ fld (h fld hf hw)
  | .listing _ _ _ ex, h => fun fld hf hw => hPQ fld (h fld hf hw)
  | .file .., _ => trivial
  | .close, _ => trivial
  | .proxy .., _ => trivial
  | .cycle _, _ => trivial
  | .limit .., _ => trivial

theorem condFinal_locs (h : HttpConf) (req : Request) (P : Bytes × Bytes → Prop) (f : Final)
    (hf : f.Locs P) : (condFinal h req f).Locs P := by
  revert hf
  unfold condFinal
  split
  · intro hf
    split
    · exact hf
    · exact hf
    · exact locs_errorFinal h 412 (by simp)
  · intro hf
    split
    · exact hf
    · exact hf
    · exact locs_errorFinal h 412 (by simp)
  · exact id

/-- **Every `Location` the server sends is safe, or the operator's own text.** For every
configuration, port, connection, request, credential and file system: each `Location` field (by
wire name) of the in-memory answer `answerRequest` gives the shell is `redirectLocation` of
something (so it has the shape of `redirectLocation_shape`), or a literal of the configuration of
the chosen server: an `error_page` URL or an `add_header` entry. -/
theorem answerRequest_locations (h : HttpConf) (port : Nat) (tls : Bool) (sni : Option Bytes)
    (req : Request) (vars : Server → Vars) (users : Bytes → List (Bytes × Bytes))
    (o : Bytes → Option Kind) (code : Nat) (ct body : Bytes) (ex : List (Bytes × Bytes))
    (hr : (answerRequest h port tls sni req vars users).run o = .simple code ct body ex) :
    ∀ fld ∈ ex, wireName fld.1 = b!"location" →
      (∃ abs e, fld.2 = redirectLocation abs e) ∨
      ∃ sv, selectServer h.servers port req.host = some sv ∧ CfgLoc h sv fld := by
  let P : Bytes × Bytes → Prop := fun fld => (∃ abs e, fld.2 = redirectLocation abs e) ∨
      ∃ sv, selectServer h.servers port req.host = some sv ∧ CfgLoc h sv fld
  have hsr : ((serveRequest h port req vars users).run o).Locs P := by
    unfold serveRequest
    split
    · exact locs_errorFinal h _ (by simp)
    · rename_i sv hsv
      split
      · exact locs_errorFinal h _ (by simp)
      · rename_i np _
        refine locs_mono _ P ?_ _ (serveLoop_locs _ o _ _ _ _ _ (by intro _ _ he; cases he))
        intro fld hfld
        rcases hfld with h1 | h1
        · exact Or.inl h1
        · exact Or.inr ⟨sv, hsv, h1⟩
  have hfin : ((answerRequest h port tls sni req vars users).run o).Locs P := by
    unfold answerRequest
    split
    · exact locs_errorFinal h _ (by simp)
    · rw [sstep_mapFinal_run]
      exact condFinal_locs h req P _ hsr
  rw [hr] at hfin
  exact hfin

/-- The bytes of a safe `Location` go on the wire unchanged (`renderHead` cleans values with
`cleanValue`, which keeps them). -/
theorem locByte_field (c : UInt8) (h : locByteOk c = true) : fieldByteOk c = true :=
  u8_forall_rfc (P := fun c => locByteOk c = true → fieldByteOk c = true) (by decide +kernel) c h

theorem locByte_not_ws (c : UInt8) (h : locByteOk c = true) : isWS c = false :=
  u8_forall_rfc (P := fun c => locByteOk c = true → isWS c = false) (by decide +kernel) c h

theorem cleanValue_location (loc : Bytes) (h : ∀ c ∈ loc, locByteOk c = true) :
    cleanValue loc = loc := by
  unfold cleanValue
  rw [List.filter_eq_self.mpr (fun c hc => locByte_field c (h c hc))]
  exact trimWS_noWS loc (fun c hc => locByte_not_ws c (h c hc))

/-! ## 4. `nginx -t`: no redirect through an empty `$server_name` -/

theorem elabServer_redirect_host (d : Directive) (sv : Server) (h : elabServer d = .ok sv) :
    ∀ t, serverNameRedirect sv = some t → sv.primaryName ≠ [] := by
  unfold elabServer at h
  rw [ebind_ok] at h
  obtain ⟨_, _, h⟩ := h
  rw [ebind_ok] at h
  obtain ⟨_, _, h⟩ := h
  rw [ebind_ok] at h
  obtain ⟨_, _, h⟩ := h
  rw [ebind_ok] at h
  obtain ⟨_, hc, h⟩ := h
  rw [epure_ok] at h
  subst h
  intro t ht hn
  unfold checkRedirectHost at hc
  unfold Server.primaryName at hn
  rw [if_pos (by rw [hn]; rfl), ht] at hc
  cases hc

/-- **`nginx -t` refuses a redirect to `$server_name` when the server has no name.** If the
configuration is accepted, every server one of whose redirect `return`s (server or location
level) uses `$server_name` has a non-empty first `server_name`, so the variable never expands to
nothing in a `Location` (`https://$server_name$request_uri` cannot become
`https:////evil.com/x`). -/
theorem elabConfig_redirect_host (ds : List Directive) (cfg : Config) (w : List String)
    (h : elabConfig ds = .ok (cfg, w)) :
    ∀ sv ∈ cfg.http.servers, ∀ t, serverNameRedirect sv = some t → sv.primaryName ≠ [] := by
  obtain ⟨st, hst, hhttp, rfl, _⟩ := elabConfig_ok ds cfg w h
  rcases mainFold_http ds {} st hst with ⟨e, _, _⟩ | ⟨_, _, hd, _, hh⟩
  · rw [hhttp] at e; cases e
  obtain ⟨hb, _, _, hf⟩ := elabHttp_ok hd _ hh
  obtain ⟨svs, hsvs, he⟩ := httpFold_servers hb {} _ hf
  intro sv hsv t ht
  have hsv' : sv ∈ svs := by rw [he] at hsv; simpa using hsv
  obtain ⟨sd, _, sv0, hsv0, hsveq⟩ := Forall2.mem_right hsvs sv hsv'
  have := elabServer_redirect_host sd sv0 hsv0 t
  rw [hsveq] at ht ⊢
  exact this ht

/-! ## 4b. Variables: `nginx -t` lets through only what routing expands -/

/-- **Routing knows exactly the variables `routeVarKnown` names**, for every request: `Vars.lookup`
gives a value for `n` (whatever the request) exactly when `routeVarKnown n`. The values land in a
`return` body, a `Location` (made safe by `redirectTarget`, R33, for every `Vars`), or a
`try_files` path (normalised into safe segments, R7, for every `Vars`), so every implemented
variable, `$arg_NAME`, `$http_NAME` and `$cookie_NAME` included, is sanitised where it lands by
the theorems that quantify over all `Vars`. -/
theorem lookup_isSome_iff (v : Vars) (n : Bytes) : (v.lookup n).isSome = routeVarKnown n := by
  by_cases hk : routeVarNames.contains n = true
  · simp only [routeVarNames, List.contains_cons, List.contains_nil, Bool.or_false,
      Bool.or_eq_true, beq_iff_eq] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp [Vars.lookup] <;> decide)
  · simp only [routeVarNames, List.contains_cons, List.contains_nil, Bool.or_false,
      Bool.or_eq_true, beq_iff_eq, not_or] at hk
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := hk
    unfold Vars.lookup routeVarKnown
    simp [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, routeVarNames, varPrefixes]
    by_cases p0 : isCapName n = true
    · rw [if_pos p0]; simp [p0]
    rw [if_neg p0]
    have q0 : isCapName n = false := by simpa using p0
    by_cases p1 : isPrefixB b!"arg_" n = true ∧ 4 < n.length
    · rw [if_pos p1]; simp [p1.1, p1.2]
    rw [if_neg p1]
    have q1 : (isPrefixB b!"arg_" n && decide (4 < n.length)) = false := by
      cases hp : isPrefixB b!"arg_" n <;> simp_all
    by_cases p2 : isPrefixB b!"http_" n = true ∧ 5 < n.length
    · rw [if_pos p2]; simp [p2.1, p2.2]
    rw [if_neg p2]
    have q2 : (isPrefixB b!"http_" n && decide (5 < n.length)) = false := by
      cases hp : isPrefixB b!"http_" n <;> simp_all
    by_cases p3 : isPrefixB b!"cookie_" n = true ∧ 7 < n.length
    · rw [if_pos p3]; simp [p3.1, p3.2]
    rw [if_neg p3]
    have q3 : (isPrefixB b!"cookie_" n && decide (7 < n.length)) = false := by
      cases hp : isPrefixB b!"cookie_" n <;> simp_all
    rw [q0, q1, q2, q3]; rfl

/-- **A directive's arguments as `nginx -t` accepts them** (`argsError` gives nothing): in an
expanding directive (`return`, `try_files`) every variable is one routing knows (so none is sent
as text), and a `return` redirect's text passes `redirectTextError`. -/
theorem argsError_expanding (d : Directive) (h : argsError d = none)
    (hd : expandingDirectives.contains d.name = true) :
    (∀ x ∈ argRefs d.args, routeVarKnown x = true) ∧
    (d.name = b!"return" → ∀ t, returnRedirectText d.args = some t → redirectTextError t = none) := by
  unfold argsError at h
  rw [if_pos hd] at h
  split at h
  · split at h <;> (try split at h) <;> simp at h
  · rename_i hf
    refine ⟨fun x hx => ?_, fun hn t ht => ?_⟩
    · rw [List.find?_eq_none] at hf
      simpa using hf x hx
    · rw [if_pos (by simp [hn]), ht] at h
      simpa using h

/-- **No variable in a directive that is not expanded**, and an absolute `index` file only last:
for the directives whose arguments are used as written (`alias`, `root`, `index`, `error_page`,
`add_header`, …; `proxy_pass` takes regex captures only), an accepted directive refers to no
variable at all; in an accepted
`index`, only the last name may be absolute (nginx: "only the last index … should be absolute"),
and an absolute name is a path that normalises. -/
theorem argsError_literal (d : Directive) (h : argsError d = none)
    (hd : literalDirectives.contains d.name = true) :
    argRefs d.args = [] ∧ (d.name = b!"index" → (∀ a ∈ d.args.dropLast, a.head? ≠ some 47) ∧
      ∀ a ∈ d.args, a.head? = some 47 → (normalizeDecoded a).isSome = true) := by
  have hdis : ∀ n, literalDirectives.contains n = true → expandingDirectives.contains n = false := by
    intro n hn
    simp only [literalDirectives, List.contains_cons, List.contains_nil, Bool.or_false,
      Bool.or_eq_true, beq_iff_eq] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hne := hdis d.name hd
  unfold argsError at h
  rw [if_neg (by rw [hne]; decide), if_pos hd] at h
  split at h
  · simp at h
  · rename_i hh
    refine ⟨List.head?_eq_none_iff.mp hh, fun hn => ?_⟩
    split at h
    · simp at h
    · rename_i hc
      constructor
      · intro a ha hs
        apply hc
        rw [hn, beq_self_eq_true, Bool.true_and, Bool.or_eq_true]
        exact Or.inl (List.any_eq_true.mpr ⟨a, ha, by simp [hs]⟩)
      · intro a ha hs
        cases hn' : normalizeDecoded a with
        | some _ => rfl
        | none =>
          exfalso; apply hc
          rw [hn, beq_self_eq_true, Bool.true_and, Bool.or_eq_true]
          exact Or.inr (List.any_eq_true.mpr ⟨a, ha, by simp [hs, hn']⟩)

/-- **Accepted directives pass `argsError`** (part of `Accepted`, which `nginx -t` checks for every
directive of every block, R28). -/
theorem accepted_args (ctx : Ctx) (d : Directive) (h : Accepted ctx d) : argsError d = none := h.2.1

/-- **The re-review's unknown variables are refused**: `return 200 "cap=$0"` (`$0` is not a
capture in nginx), `return 200 "[$foo]"`,
`alias /srv/$host/`, `error_page 404 /e/$uri`, `proxy_pass http://h/$uri`, `index /index.html a.html`
(absolute but not last), `index /../x.html`, and the redirects `https://example.com@evil.com/`, `https://$args/`, `http://:80/` are refused;
`http://example.com:$server_port/` and `http://$host$server_port/` are refused;
`$arg_a`, `$http_user_agent`, `$cookie_c`, `https://$host$request_uri`, `index a.html /index.html`
and `http://$host:$server_port$uri$is_args$args` are accepted. -/
theorem vector_args_refused :
    (argsError (.mk b!"return" [b!"200", b!"cap=$0"] none)).isSome = true ∧
    (argsError (.mk b!"return" [b!"200", b!"[$foo]"] none)).isSome = true ∧
    (argsError (.mk b!"alias" [b!"/srv/$host/"] none)).isSome = true ∧
    (argsError (.mk b!"error_page" [b!"404", b!"/e/$uri"] none)).isSome = true ∧
    (argsError (.mk b!"proxy_pass" [b!"http://h/$uri"] none)).isSome = true ∧
    (argsError (.mk b!"index" [b!"/index.html", b!"a.html"] none)).isSome = true ∧
    (argsError (.mk b!"index" [b!"/../x.html"] none)).isSome = true ∧
    argsError (.mk b!"index" [b!"a.html", b!"/index.html"] none) = none ∧
    argsError (.mk b!"return" [b!"301", b!"http://$host:$server_port$uri$is_args$args"] none) = none ∧
    (argsError (.mk b!"return" [b!"301", b!"http://example.com:$server_port/"] none)).isSome = true ∧
    (argsError (.mk b!"return" [b!"301", b!"http://$host$server_port/"] none)).isSome = true ∧
    (argsError (.mk b!"return" [b!"302", b!"https://example.com@evil.com/"] none)).isSome = true ∧
    (argsError (.mk b!"return" [b!"302", b!"https://$args/"] none)).isSome = true ∧
    (argsError (.mk b!"return" [b!"302", b!"http://:80/"] none)).isSome = true ∧
    (argsError (.mk b!"return" [b!"302", b!"https://example.com$args"] none)).isSome = true ∧
    argsError (.mk b!"return" [b!"200", b!"[$arg_a] [$http_user_agent] [$cookie_c]"] none) = none ∧
    argsError (.mk b!"return" [b!"301", b!"https://$host$request_uri"] none) = none ∧
    argsError (.mk b!"try_files" [b!"/q/$args.html", b!"/index.html"] none) = none := by
  decide +kernel

/-- **`$arg_NAME`, `$http_NAME`, `$cookie_NAME` read the request**, as nginx does. -/
theorem vector_request_vars :
    ({ (default : Vars) with args := b!"x=1&A=2&a=3" }).lookup b!"arg_a" = some b!"2" ∧
    ({ (default : Vars) with headers := [(b!"user-agent", b!"UA1")] }).lookup b!"http_user_agent" =
      some b!"UA1" ∧
    ({ (default : Vars) with headers := [(b!"cookie", b!"x=1; c=v; c=w")] }).lookup b!"cookie_c" =
      some b!"v" ∧
    ({ (default : Vars) with args := b!"b=1" }).lookup b!"arg_a" = some [] ∧
    (default : Vars).lookup b!"1" = some [] ∧ (default : Vars).lookup b!"0" = none ∧
    (default : Vars).lookup b!"foo" = none := by
  decide +kernel

/-! ## 4c. `ssl` is per address and port -/

/-- **One address and port, one protocol** (re-review: a plain server sharing a port with an `ssl`
one was served over TLS with the other's certificate). In a configuration `nginx -t` accepts,
any two `listen`s (of any servers) with the same address and port agree on `ssl`. So the shell's
one socket per address and port (`ssl` if any of its `listen`s says so) speaks TLS exactly to the
servers that asked for it, and every server on a TLS socket has an `ssl` listen (and so a
certificate, which the shell requires at startup). -/
theorem elabConfig_ssl_consistent (ds : List Directive) (cfg : Config) (w : List String)
    (h : elabConfig ds = .ok (cfg, w)) :
    ∀ s ∈ cfg.http.servers, ∀ s' ∈ cfg.http.servers, ∀ l ∈ s.listens, ∀ l' ∈ s'.listens,
      l.addr = l'.addr → l.port = l'.port → l.ssl = l'.ssl := by
  obtain ⟨st, _, _, rfl, _, hc⟩ := elabConfig_ok ds cfg w h
  intro s hs s' hs' l hl l' hl' ha hp
  unfold sslConflict at hc
  rw [List.find?_eq_none] at hc
  have hlm : l ∈ st.cfg.http.servers.flatMap (·.listens) := List.mem_flatMap.mpr ⟨s, hs, hl⟩
  have hl'm : l' ∈ st.cfg.http.servers.flatMap (·.listens) := List.mem_flatMap.mpr ⟨s', hs', hl'⟩
  have := hc l hlm
  simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, not_exists,
    not_and] at this
  have key := this l' hl'm ⟨ha.symm, hp.symm⟩
  cases hss : l.ssl <;> cases hss' : l'.ssl
  · rfl
  · rw [hss, hss'] at key; exact absurd (by decide) key
  · rw [hss, hss'] at key; exact absurd (by decide) key
  · rfl

/-- The refusal, concretely: `listen 443 ssl` in one server and `listen 443` in another. -/
theorem vector_ssl_conflict :
    (sslConflict [{ listens := [{ addr := none, port := 443, default := false, ssl := true }] },
      { listens := [{ addr := none, port := 443, default := false, ssl := false }] }]).isSome = true ∧
    sslConflict [{ listens := [{ addr := none, port := 443, default := false, ssl := true }] },
      { listens := [{ addr := some "127.0.0.1", port := 443, default := false, ssl := false }] }] = none := by
  decide +kernel

/-! ## 5. Request line and response field names -/

/-- **`parseVersion` exactly.** It accepts `HTTP/1.0` (minor 0) and `HTTP/1.1` … `HTTP/1.9`
(minor 1: RFC 9110 §2.5, a server SHOULD treat a higher minor version of a major version it
implements as the highest minor version it supports), and nothing else. -/
theorem parseVersion_ok (v : Bytes) (m : Nat) :
    parseVersion v = .ok m ↔
      (v = b!"HTTP/1.0" ∧ m = 0) ∨
      (∃ d, isDigit d = true ∧ d ≠ 48 ∧ v = b!"HTTP/1." ++ [d] ∧ m = 1) := by
  constructor
  · intro h
    unfold parseVersion at h
    split at h
    · rename_i a b
      by_cases h1 : a = 49 ∧ b = 48
      · obtain ⟨rfl, rfl⟩ := h1
        simp at h
        exact Or.inl ⟨rfl, h.symm⟩
      · by_cases h2 : a = 49 ∧ isDigit b = true
        · obtain ⟨rfl, hb⟩ := h2
          have hb0 : b ≠ 48 := fun e => h1 ⟨rfl, e⟩
          simp [hb0, hb] at h
          exact Or.inr ⟨b, hb, hb0, rfl, h.symm⟩
        · exfalso
          have h1' : ¬ ((a == 49 && b == 48) = true) := by simpa using h1
          have h2' : ¬ ((a == 49 && isDigit b) = true) := by simpa using h2
          rw [if_neg h1', if_neg h2'] at h
          split at h <;> cases h
    · cases h
  · rintro (⟨rfl, rfl⟩ | ⟨d, hd, hd0, rfl, rfl⟩)
    · rfl
    · show parseVersion [72, 84, 84, 80, 47, 49, 46, d] = .ok 1
      simp [parseVersion, hd, hd0]

/-- **Response field names are made of `tchar`s** (RFC 9110 §5.1): `renderHead` writes
`cleanName n`, which keeps exactly the token bytes of `n`. -/
theorem cleanName_tchar (n : Bytes) : ∀ c ∈ cleanName n, isTChar c = true :=
  fun c hc => mem_cleanName n c hc

end LeanNginx.Spec
