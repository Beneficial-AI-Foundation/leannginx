import LeanNginx.SpecChallenge
import LeanNginx.SpecProxy2
import LeanNginx.SpecFeat
/-!
# Lengths the server reads back, and the upstream `Host` (RFC 9110 §2.3, RFC 9112 §3.2)

* RFC 9110 §2.3: "a recipient MUST be able to parse and process protocol element lengths that are
  at least as long as the values that it generates for those same protocol elements in other
  messages." The server reads request targets of at most `maxTarget` bytes (414 beyond,
  `parseTarget`); the targets it generates are the ones it sends upstream. Strict re-encoding can
  make them longer than the client's; `proxyTo` refuses (414) a target longer than `maxTarget`, so
  every target the server sends upstream is one it would read itself (`serveRequest_proxy_len`).
  Field lines are read back at any length (R70).
* RFC 9112 §3.2: the `Host` a client sends is the authority of the target URI. The upstream's
  `Host` is the configured upstream's authority (R36), or a `proxy_set_header Host` value only
  when it is a valid authority (`hostOk`: reg-name or `[IPv6]`, optional port, the rule applied to
  clients' `Host`); any other value falls back to the configured one (`proxyPlan_host_valid`).
-/

namespace LeanNginx.Spec
open LeanNginx LeanNginx.Proofs

/-- The serving loop with the hop's action at hand: an invariant of the pending error that every
hop keeps, and a property of every final answer a hop gives, given a property `A` of the actions
hops can take, are properties of the loop's answer. -/
theorem serveLoop_inv_act (c : ServeCtx) (o : Bytes → Option Kind) (A : NPath → Action → Prop)
    (hA : ∀ np q m n, A np ((c.hopAt np q m n).run o))
    (I : Option (Nat × List (Bytes × Bytes)) → Prop) (Q : Final → Prop)
    (hcycle : ∀ u, Q (.cycle u)) (hlimit : ∀ a n, Q (.limit a n))
    (hfin : ∀ np q m e a f, I e → A np a → hopOf c np q m e a = .final f → Q f)
    (hagain : ∀ np q m e a np' q' m' e', I e → A np a → hopOf c np q m e a = .again np' q' m' e' → I e') :
    ∀ fuel np q m e, I e → Q ((serveLoop c fuel np q m e).run o)
  | 0, np, q, m, e, _ => by simp only [serveLoop, SStep.run]; exact hcycle _
  | fuel + 1, np, q, m, e, hi => by
    simp only [serveLoop]
    split
    · simp only [SStep.run]; exact hlimit _ _
    rw [run_andThen]
    have ha := hA np q m (fuel + 1)
    generalize (c.hopAt np q m (fuel + 1)).run o = b at ha
    split
    · rename_i f hf
      exact hfin np q m e b f hi ha hf
    · rename_i np' q' m' e' hf
      exact serveLoop_inv_act c o A hA I Q hcycle hlimit hfin hagain fuel np' q' m' e'
        (hagain np q m e b np' q' m' e' hi ha hf)

/-- `route` forwards only targets of at most `maxTarget` bytes. -/
theorem route_proxy_len (h : HttpConf) (sv : Server) (req : Request) (v : Vars) (np : NPath)
    (o : Bytes → Option Kind) (up : Upstream) (target : Bytes)
    (hr : (route h sv req v np).run o = .proxy up target) : target.length ≤ maxTarget := by
  unfold route at hr
  split at hr
  · exact absurd hr (by unfold retAction; split <;> (try split) <;> simp [Step.run])
  · simp only at hr
    split at hr
    · exact absurd hr (by unfold retAction; split <;> (try split) <;> simp [Step.run])
    · split at hr
      · simp [Step.run] at hr
      split at hr
      · simp [Step.run] at hr
      · simp only [Step.run] at hr
        obtain ⟨rfl, rfl, -, hl⟩ := proxyTo_proxy hr
        exact hl
    · split at hr
      · simp [Step.run] at hr
      · split at hr
        · exact absurd hr (Proofs.noProxy_run o _ (Proofs.tryFiles_noProxy _ _ _ _ _ _ _) up target)
        · exact absurd hr (Proofs.noProxy_run o _ (Proofs.serveStatic_noProxy _ _ _ _) up target)

theorem hopAt_proxy_len (c : ServeCtx) (np : NPath) (q : Option Bytes) (m : Bytes) (n : Nat)
    (o : Bytes → Option Kind) : ∀ up t, (c.hopAt np q m n).run o = .proxy up t → t.length ≤ maxTarget := by
  intro up t h
  rcases hopAt_cases c np q m n with ⟨code, he⟩ | he
  · rw [he] at h; simp [Step.run] at h
  · rw [he] at h
    unfold ServeCtx.hop at h
    dsimp only [routeAuth] at h
    split at h
    · simp [Step.run] at h
    · split at h
      · simp [Step.run] at h
      · exact route_proxy_len _ _ _ _ _ _ _ _ h

/-- **Every target sent upstream is one the server would read** (RFC 9110 §2.3). For every
configuration, request, file system and limiter state: if `serveRequest` answers by forwarding,
the target it forwards is at most `maxTarget` bytes, the longest request target the server accepts
(`parseTarget` answers 414 beyond it, `parseRequest_target_bound`). -/
theorem serveRequest_proxy_len (h : HttpConf) (port : Nat) (req : Request) (vars : Server → Vars)
    (users : Bytes → List (Bytes × Bytes)) (o : Bytes → Option Kind) (up : Upstream)
    (t m : Bytes) (fb : Bool) (adds sets : List (Bytes × Bytes)) (vs : Vars)
    (hr : (serveRequest h port req vars users).run o = .proxy up t m fb adds sets vs) :
    t.length ≤ maxTarget := by
  unfold serveRequest at hr
  split at hr
  · simp [SStep.run, errorFinal] at hr
  · split at hr
    · simp [SStep.run, errorFinal] at hr
    · rename_i sv _ _ np _
      have key := serveLoop_inv_act
        { h, sv, req, v0 := vars sv, port, users, authz := header? req.headers b!"authorization" } o
        (fun _ a => ∀ up t, a = .proxy up t → t.length ≤ maxTarget)
        (fun np q m n up t ha => hopAt_proxy_len _ np q m n o up t ha)
        (fun _ => True)
        (fun f => ∀ up t m fb adds sets vs, f = .proxy up t m fb adds sets vs → t.length ≤ maxTarget)
        (fun _ => by simp) (fun _ _ => by simp)
        (fun np q m e a f _ ha hf => by
          intro up t m' fb adds sets vs hfp
          subst hfp
          cases a with
          | proxy up' t' =>
            simp only [hopOf, Hop.final.injEq, Final.proxy.injEq] at hf
            obtain ⟨rfl, rfl, -⟩ := hf
            exact ha _ _ rfl
          | internal => simp [hopOf] at hf
          | error code =>
            simp only [hopOf] at hf
            split at hf
            · split at hf
              · simp at hf
              · split at hf
                · simp at hf
                · simp [errorFinal] at hf
            · simp [errorFinal] at hf
            · simp [errorFinal] at hf
          | autoindex => simp only [hopOf] at hf; split at hf <;> simp at hf
          | file => simp [hopOf] at hf
          | redirect => simp [hopOf] at hf
          | text => simp [hopOf] at hf
          | close => simp [hopOf] at hf)
        (fun _ _ _ _ _ _ _ _ _ _ _ _ => trivial)
        maxHops np req.query req.method none trivial
      exact key up t m fb adds sets vs hr

/-- **The upstream `Host` is a valid authority or the configured one** (RFC 9112 §3.2). -/
theorem setHost_valid (es : List (Bytes × Bytes)) (dflt : Bytes) :
    setHost es dflt = dflt ∨ hostOk (setHost es dflt) = true := by
  unfold setHost
  split
  · split
    · rename_i hv; exact .inr hv
    · exact .inl rfl
  · exact .inl rfl

/-- **The `Host` the proxy sends is the configured upstream's or a valid authority.** For every
forwarded request, the one `Host` field of the upstream request (R36) is the configured upstream's
authority (`proxy_pass` host and port) or a `proxy_set_header Host` value that is a valid
authority (`hostOk`); a value that expands to anything else (empty, `*.example.com`, a client's
`Host` with spaces) is not sent. -/
theorem proxyPlan_host_valid (pseudo : Bytes) (minor : Nat) (method host : Bytes)
    (hs : List (Bytes × Bytes)) (bodyLen : Nat) (look : Bytes → Option Bytes)
    (sets fs : List (Bytes × Bytes))
    (h : proxyPlan pseudo minor method host hs bodyLen look sets = .forward fs) :
    ∃ v, fs.filter (fun f => wireName f.1 == b!"host") = [(b!"Host", v)] ∧
      (v = host ∨ hostOk v = true) := by
  refine ⟨_, proxyPlan_host pseudo minor method host hs bodyLen look sets fs h, ?_⟩
  split
  · split
    · rename_i hv; exact .inr hv
    · exact .inl rfl
  · exact .inl rfl

/-- Vectors: a valid `Host` value is sent; an empty one, a wildcard server name and a value with a
space fall back to the upstream's own. -/
theorem vector_set_host :
    setHost [(b!"Host", b!"example.com:8080")] b!"up" = b!"example.com:8080" ∧
    setHost [(b!"Host", b!"[::1]")] b!"up" = b!"[::1]" ∧
    setHost [(b!"Host", b!"")] b!"up" = b!"up" ∧
    setHost [(b!"Host", b!"*.example.com")] b!"up" = b!"up" ∧
    setHost [(b!"Host", b!"a b")] b!"up" = b!"up" ∧
    setHost [] b!"up" = b!"up" := by decide +kernel

/-- Vectors: a forwarded target of `maxTarget` bytes is sent; one byte more is 414. -/
theorem vector_proxy_len :
    proxyTo { host := "u", port := 80, uri := none } (List.replicate 8192 47) none =
      .proxy { host := "u", port := 80, uri := none } (List.replicate 8192 47) ∧
    proxyTo { host := "u", port := 80, uri := none } (List.replicate 8193 47) none = .error 414 := by
  have h1 : (withQuery (List.replicate 8192 (47 : UInt8)) none).length ≤ maxTarget := by
    simp only [withQuery, List.length_replicate, maxTarget, Nat.le_refl]
  have h2 : ¬ (withQuery (List.replicate 8193 (47 : UInt8)) none).length ≤ maxTarget := by
    simp only [withQuery, List.length_replicate, maxTarget]
    omega
  have h0 : ∀ l : Bytes, (({ host := "u", port := 80, uri := none } : Upstream).uri.isNone ||
      proxyPathOk l) = true := fun _ => rfl
  constructor
  · unfold proxyTo
    simp only [h0, h1, ↓reduceIte]
    rfl
  · unfold proxyTo
    simp only [h0, h2, ↓reduceIte]

end LeanNginx.Spec
