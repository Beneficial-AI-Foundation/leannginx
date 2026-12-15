import LeanNginx.SpecConn
import LeanNginx.SpecVhost
/-!
# The certificate of a TLS connection comes from the servers of its local address

nginx first takes the servers whose `listen` matches the address and port a connection was
accepted on, and only among those looks at the SNI name or the default server ("How nginx
processes a request"; nginx-tests `ssl_sni.t`, `http_listen.t`). `pickIdentityAt`, what
`Main.pickIdentity` runs for every TLS handshake, does the same: `pickIdentityBy` over
`localServers servers la port`. So a certificate configured for `listen 127.0.0.1:443` is never
sent on a connection to another address, whatever SNI name the client asks for.

* `pickIdentityAt_local`: the identity chosen is that of a configured server with a `listen` on the
  connection's port that names the connection's address, or names every address while no server
  names that address on the port.
* `pickIdentityAt_cert`: the server `certServer` picks among the address's servers (the SNI name's,
  or the default) gives its own identity when it has one.
* `pickIdentityAt_wildcard`: when every `listen` on the port is for every address (`listen 443`,
  `*:443`, `0.0.0.0:443`, `[::]:443`), the choice is `pickIdentityBy` over the whole
  configuration, as before the address was taken into account.

Same rules as `Spec.lean`: every theorem has a docstring, vectors are kernel-checked,
`./audit.sh` checks the axioms.
-/

set_option linter.unusedSimpArgs false

namespace LeanNginx.Spec
open LeanNginx LeanNginx.Proofs

/-! ## 1. Only the servers of the connection's address -/

/-- **A certificate only comes from a server listening on the connection's address and port.**
For every configuration, local address `la` (what `getsockname` reports; `unknown` if it could not
be read), port and SNI name: an identity `pickIdentityAt` returns is the identity of a configured
server `s0` (by its index) that has a `listen` on that port which either names `la` itself
(IPv4-mapped IPv6 read as IPv4), or names every address while no server at all names `la` on that
port. -/
theorem pickIdentityAt_local {α : Type} (ident : Nat → Option α) (servers : List Server)
    (la : ClientAddr) (port : Nat) (sni : Option Bytes) (i : α)
    (hp : pickIdentityAt ident servers la port sni = some i) :
    ∃ s0 ∈ servers, ident s0.idx = some i ∧ ∃ l ∈ s0.listens, l.port = port ∧
      ((la.unmapped ≠ .unknown ∧ listenAddr l = some la.unmapped) ∨
       (listenAddr l = none ∧ ∀ s' ∈ servers, ∀ l' ∈ s'.listens, l'.port = port →
          la.unmapped = .unknown ∨ listenAddr l' ≠ some la.unmapped)) := by
  obtain ⟨sv, hm, hi⟩ := (pickIdentityBy_spec (fun sv => ident sv.idx) _ port sni).2.2 i hp
  obtain ⟨s0, hs0, he, hne, hls⟩ := localServers_mem servers la port sv (List.mem_filter.mp hm).1
  have hidx : sv.idx = s0.idx := by
    have h := congrArg Server.idx he
    exact h
  have hi' : ident s0.idx = some i := hidx ▸ hi
  obtain ⟨l, hl⟩ : ∃ l, l ∈ sv.listens := by
    cases h : sv.listens with
    | nil => exact absurd h hne
    | cons a t => exact ⟨a, by simp⟩
  obtain ⟨hl0, hor⟩ := hls l hl
  refine ⟨s0, hs0, hi', l, hl0, ?_⟩
  rcases hor with h1 | ⟨h1, h2⟩
  · obtain ⟨hpl, hu, ha⟩ := (onAddr_iff l la port).mp h1
    exact ⟨hpl, Or.inl ⟨hu, ha⟩⟩
  · obtain ⟨hpl, ha⟩ := (onAny_iff l port).mp h1
    refine ⟨hpl, Or.inr ⟨ha, fun s' hs' l' hl' hpl' => ?_⟩⟩
    by_cases hu : la.unmapped = .unknown
    · exact Or.inl hu
    · right
      intro hc
      have h4 : l'.onAddr la port = true := (onAddr_iff l' la port).mpr ⟨hpl', hu, hc⟩
      rw [h2 s' hs' l' hl'] at h4
      cases h4

/-- **The SNI name's (or the default) server among the address's servers gives its own
certificate.** When `certServer`, run over the servers of the connection's address
(`localServers`), picks a server that has an identity, that identity is the one used. -/
theorem pickIdentityAt_cert {α : Type} (ident : Nat → Option α) (servers : List Server)
    (la : ClientAddr) (port : Nat) (sni : Option Bytes) (sv : Server) (i : α)
    (hc : certServer (localServers servers la port) port sni = some sv)
    (hi : ident sv.idx = some i) :
    pickIdentityAt ident servers la port sni = some i :=
  (pickIdentityBy_spec (fun sv => ident sv.idx) _ port sni).1 sv i hc hi

/-! ## 2. Configurations without addresses choose as before -/

/-- A server with only its `listen`s on every address of `port`. -/
def onAnyPart (port : Nat) (s : Server) : Server :=
  { s with listens := s.listens.filter (·.onAny port) }

theorem certAddr_find_map (g : Server → Server) (p : Server → Bool) :
    ∀ (L : List Server), (∀ x ∈ L, p (g x) = p x) → (L.map g).find? p = (L.find? p).map g
  | [], _ => rfl
  | x :: xs, h => by
    have hx := h x List.mem_cons_self
    have ih := certAddr_find_map g p xs (fun y hy => h y (List.mem_cons_of_mem _ hy))
    show List.find? p (g x :: xs.map g) = (List.find? p (x :: xs)).map g
    rw [List.find?_cons, List.find?_cons, hx]
    cases p x <;> first | exact ih | rfl | simp [ih]

theorem certAddr_wildFold_map (h : Bytes) (port : Nat) :
    ∀ (L : List Server) (acc : Option (Server × Nat)),
      (L.map (onAnyPart port)).foldl (bestWildcard.wildStep h) (acc.map fun b => (onAnyPart port b.1, b.2)) =
        (L.foldl (bestWildcard.wildStep h) acc).map fun b => (onAnyPart port b.1, b.2)
  | [], _ => rfl
  | x :: xs, acc => by
    rw [List.map_cons, List.foldl_cons, List.foldl_cons, ← certAddr_wildFold_map h port xs]
    congr 1
    have hk : wildScore h (onAnyPart port x) = wildScore h x := rfl
    rcases acc with _ | ⟨b, kb⟩
    · by_cases h0 : wildScore h x = 0
      · simp [bestWildcard.wildStep, hk, h0]
      · simp [bestWildcard.wildStep, hk, h0]
    · by_cases h0 : wildScore h x = 0
      · simp [bestWildcard.wildStep, hk, h0]
      · by_cases hlt : kb < wildScore h x
        · simp [bestWildcard.wildStep, hk, h0, hlt]
        · simp [bestWildcard.wildStep, hk, h0, hlt]

theorem certAddr_bestWildcard_map (h : Bytes) (port : Nat) (L : List Server) :
    bestWildcard h (L.map (onAnyPart port)) = (bestWildcard h L).map (onAnyPart port) := by
  unfold bestWildcard
  have hf : (L.map (onAnyPart port)).foldl (bestWildcard.wildStep h) none =
      (L.foldl (bestWildcard.wildStep h) none).map fun b => (onAnyPart port b.1, b.2) :=
    certAddr_wildFold_map h port L none
  rw [hf]
  cases L.foldl (bestWildcard.wildStep h) none <;> rfl

theorem certAddr_orElse_map (g : Server → Server) (a b : Option Server) :
    (a.map g <|> b.map g) = (a <|> b).map g := by
  cases a <;> rfl

theorem certAddr_default_any_list (port : Nat) : ∀ (ls : List Listen),
    (∀ l ∈ ls, l.port = port → listenAddr l = none) →
    ((ls.filter (·.onAny port)).any fun l => l.port == port && l.default) =
      (ls.any fun l => l.port == port && l.default)
  | [], _ => rfl
  | l :: ls, hw => by
    have ih := certAddr_default_any_list port ls (fun l' hl' => hw l' (List.mem_cons_of_mem _ hl'))
    have hl := hw l List.mem_cons_self
    by_cases hp : l.port = port
    · have ha : l.onAny port = true := (onAny_iff l port).mpr ⟨hp, hl hp⟩
      simp [List.filter_cons, ha, ih]
    · have ha : l.onAny port = false := by
        cases h : l.onAny port
        · rfl
        · exact absurd ((onAny_iff l port).mp h).1 hp
      simp [List.filter_cons, ha, ih, hp]

/-- Under "every `listen` on `port` is for every address", a server's `listen`s on `port` are all
kept by `onAnyPart`, so its `default_server` flag on the port is unchanged. -/
theorem certAddr_default_any (port : Nat) (s : Server)
    (hw : ∀ l ∈ s.listens, l.port = port → listenAddr l = none) :
    ((onAnyPart port s).listens.any fun l => l.port == port && l.default) =
      (s.listens.any fun l => l.port == port && l.default) :=
  certAddr_default_any_list port s.listens hw

theorem certAddr_port_any (port : Nat) (s : Server)
    (hw : ∀ l ∈ s.listens, l.port = port → listenAddr l = none)
    (hs : s.listens.any (·.port == port) = true) :
    (onAnyPart port s).listens.any (·.port == port) = true := by
  obtain ⟨l, hl, hpl⟩ := List.any_eq_true.mp hs
  have hp : l.port = port := by simpa using hpl
  have ha : l.onAny port = true := (onAny_iff l port).mpr ⟨hp, hw l hl hp⟩
  exact List.any_eq_true.mpr ⟨l, List.mem_filter.mpr ⟨hl, ha⟩, hpl⟩

/-- Under the same assumption, the servers of any local address on `port` are the servers on the
port, each with its `listen`s on the port. -/
theorem certAddr_localServers (servers : List Server) (la : ClientAddr) (port : Nat)
    (hw : ∀ s ∈ servers, ∀ l ∈ s.listens, l.port = port → listenAddr l = none) :
    localServers servers la port = (serversOn servers port).map (onAnyPart port) := by
  have hnamed : servers.filterMap (Server.keepListens (·.onAddr la port)) = [] := by
    apply List.filterMap_eq_nil_iff.mpr
    intro s hs
    unfold Server.keepListens
    have hnil : s.listens.filter (·.onAddr la port) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro l hl hc
      obtain ⟨hp, _, ha⟩ := (onAddr_iff l la port).mp hc
      rw [hw s hs l hl hp] at ha
      cases ha
    simp [hnil]
  simp only [localServers, hnamed, List.isEmpty_nil, ↓reduceIte]
  clear hnamed
  unfold serversOn
  induction servers with
  | nil => rfl
  | cons s ss ih =>
    have ih := ih (fun s' hs' => hw s' (List.mem_cons_of_mem _ hs'))
    have hws := hw s List.mem_cons_self
    rw [List.filterMap_cons, List.filter_cons]
    by_cases hany : s.listens.any (·.port == port) = true
    · have hne : (s.listens.filter (·.onAny port)).isEmpty = false := by
        have := certAddr_port_any port s hws hany
        cases h : (s.listens.filter (·.onAny port)) with
        | nil => simp [onAnyPart, h] at this
        | cons a t => rfl
      simp only [Server.keepListens, hne, hany, ih, onAnyPart, List.map_cons, Bool.false_eq_true,
        ↓reduceIte]
    · have hnone : (s.listens.filter (·.onAny port)).isEmpty = true := by
        apply List.isEmpty_iff.mpr
        apply List.filter_eq_nil_iff.mpr
        intro l hl hc
        obtain ⟨hp, _⟩ := (onAny_iff l port).mp hc
        exact hany (List.any_eq_true.mpr ⟨l, hl, by simp [hp]⟩)
      simp only [Server.keepListens, hnone, hany, ih, Bool.false_eq_true, ↓reduceIte]

/-- `certServer` commutes with `onAnyPart` on the servers of the port. -/
theorem certAddr_certServer (servers : List Server) (port : Nat) (sni : Option Bytes)
    (hw : ∀ s ∈ servers, ∀ l ∈ s.listens, l.port = port → listenAddr l = none) :
    certServer ((serversOn servers port).map (onAnyPart port)) port sni =
      (certServer servers port sni).map (onAnyPart port) := by
  have hmem : ∀ s ∈ serversOn servers port,
      (∀ l ∈ s.listens, l.port = port → listenAddr l = none) ∧
        s.listens.any (·.port == port) = true := by
    intro s hs
    obtain ⟨hs1, hs2⟩ := List.mem_filter.mp hs
    exact ⟨hw s hs1, hs2⟩
  have hon : serversOn ((serversOn servers port).map (onAnyPart port)) port =
      (serversOn servers port).map (onAnyPart port) := by
    unfold serversOn
    apply List.filter_eq_self.mpr
    intro s hs
    obtain ⟨s0, hs0, rfl⟩ := List.mem_map.mp hs
    exact certAddr_port_any port s0 (hmem s0 hs0).1 (hmem s0 hs0).2
  have hdef := certAddr_find_map (onAnyPart port)
    (fun s => s.listens.any fun l => l.port == port && l.default) (serversOn servers port)
    (fun s hs => certAddr_default_any port s (hmem s hs).1)
  have hhead : ((serversOn servers port).map (onAnyPart port)).head? =
      (serversOn servers port).head?.map (onAnyPart port) := by
    cases serversOn servers port <;> rfl
  cases sni with
  | some s =>
    have hname := certAddr_find_map (onAnyPart port) (fun x => x.names.contains (lowerB s))
      (serversOn servers port) (fun _ _ => rfl)
    simp only [certServer, selectServer, hon, hname, certAddr_bestWildcard_map, hdef, hhead,
      certAddr_orElse_map]
  | none =>
    simp only [certServer, defaultServer, hon, hdef, hhead, certAddr_orElse_map]

theorem certAddr_findSome_map {α : Type} (ident : Nat → Option α) (port : Nat) :
    ∀ (L : List Server), (L.map (onAnyPart port)).findSome? (fun sv => ident sv.idx) =
      L.findSome? (fun sv => ident sv.idx)
  | [] => rfl
  | x :: xs => by
    rw [List.map_cons, List.findSome?_cons, List.findSome?_cons, certAddr_findSome_map ident port xs]
    rfl

/-- **Without listen addresses, the certificate is chosen as before.** When every `listen` on
`port` is for every address (`listen 443`, `*:443`, `0.0.0.0:443`, `[::]:443`), the identity
`pickIdentityAt` chooses on a connection to any local address is `pickIdentityBy`'s over the whole
configuration. -/
theorem pickIdentityAt_wildcard {α : Type} (ident : Nat → Option α) (servers : List Server)
    (la : ClientAddr) (port : Nat) (sni : Option Bytes)
    (hw : ∀ s ∈ servers, ∀ l ∈ s.listens, l.port = port → listenAddr l = none) :
    pickIdentityAt ident servers la port sni =
      pickIdentityBy (fun sv => ident sv.idx) servers port sni := by
  unfold pickIdentityAt pickIdentityBy
  rw [certAddr_localServers servers la port hw, certAddr_certServer servers port sni hw]
  have hon : serversOn ((serversOn servers port).map (onAnyPart port)) port =
      (serversOn servers port).map (onAnyPart port) := by
    unfold serversOn
    apply List.filter_eq_self.mpr
    intro s hs
    obtain ⟨s0, hs0, rfl⟩ := List.mem_map.mp hs
    obtain ⟨hs1, hs2⟩ := List.mem_filter.mp hs0
    exact certAddr_port_any port s0 (hw s0 hs1) hs2
  rw [hon, certAddr_findSome_map]
  cases certServer servers port sni <;> rfl

/-! ## 3. Vectors -/

/-- The end-to-end check's configuration: `a.internal` with `listen 127.0.0.1:443 ssl` (identity 0)
and `b.public` with `listen 127.0.0.2:443 ssl` (identity 1). On 127.0.0.2 the client gets `b`'s
certificate whatever SNI name it sends, `a.internal`'s included; on 127.0.0.1 it gets `a`'s, also
for SNI `b.public`. A connection whose local address could not be read gets none (no server
listens on every address). Before the address was taken into account, SNI `a.internal` selected
identity 0 on every address (the last line). -/
theorem vector_cert_local_address :
    let lA : Listen := { addr := some "127.0.0.1", port := 443, default := false, ssl := true }
    let lB : Listen := { addr := some "127.0.0.2", port := 443, default := false, ssl := true }
    let a : Server := { idx := 0, names := [b!"a.internal"], listens := [lA] }
    let b : Server := { idx := 1, names := [b!"b.public"], listens := [lB] }
    pickIdentityAt some [a, b] (.v4 0x7F000002) 443 (some b!"a.internal") = some 1 ∧
    pickIdentityAt some [a, b] (.v4 0x7F000002) 443 none = some 1 ∧
    pickIdentityAt some [a, b] (.v4 0x7F000002) 443 (some b!"other") = some 1 ∧
    pickIdentityAt some [a, b] (.v4 0x7F000001) 443 (some b!"b.public") = some 0 ∧
    pickIdentityAt some [a, b] (.v4 0x7F000001) 443 none = some 0 ∧
    pickIdentityAt some [a, b] (.v6 0xFFFF7F000002) 443 (some b!"a.internal") = some 1 ∧
    pickIdentityAt some [a, b] .unknown 443 (some b!"a.internal") = none ∧
    pickIdentityBy (fun sv => some sv.idx) [a, b] 443 (some b!"a.internal") = some 0 := by
  decide +kernel

/-- A loopback-only `default_server` and a server on every address: a connection to another
address gets the every-address server's certificate (identity 1) with any SNI name; one to
127.0.0.1 gets the loopback server's (identity 0), also when the SNI name is the other server's. -/
theorem vector_cert_local_default :
    let lA : Listen := { addr := some "127.0.0.1", port := 443, default := true, ssl := true }
    let lW : Listen := { addr := none, port := 443, default := false, ssl := true }
    let a : Server := { idx := 0, names := [b!"a.internal"], listens := [lA] }
    let w : Server := { idx := 1, names := [b!"www.example"], listens := [lW] }
    pickIdentityAt some [a, w] (.v4 0xCB007109) 443 none = some 1 ∧
    pickIdentityAt some [a, w] (.v4 0xCB007109) 443 (some b!"a.internal") = some 1 ∧
    pickIdentityAt some [a, w] (.v4 0x7F000001) 443 (some b!"www.example") = some 0 ∧
    pickIdentityAt some [a, w] (.v4 0x7F000001) 443 none = some 0 := by
  decide +kernel

end LeanNginx.Spec
