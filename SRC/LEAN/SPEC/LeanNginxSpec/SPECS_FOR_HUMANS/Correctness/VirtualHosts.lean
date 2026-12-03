import SPEC.LeanNginxSpec.Vocabulary

/-!
# Correctness: Virtual hosts

Virtual hosts: the `server` block that answers is the one nginx would choose.
-/

set_option linter.unusedVariables false

namespace LeanNginxSpec
open LeanNginx LeanNginx.Proofs

/--PRIMARY SPEC
The server block that answers is configured and listens on the request's port. If some server on
that port names the host exactly, the chosen one does. A server chosen by a wildcard name
('*.example.com' or '.example.com') has a name that matches the host at a dot boundary
('*.example.com' does not match 'evil-example.com'), and the longest matching wildcard wins. When
no server on the port names the host and no wildcard matches it, or there is no host, the port's
default_server answers, else the first server on that port.

**R24. The server block is chosen as nginx does, and only for hosts it names.** The chosen
server is configured and listens on the request's port. If some server on that port names the
host exactly, the chosen one does. A server chosen by wildcard has a `*.dom`/`.dom` name that
matches the host (with the dot boundary: `*.example.com` does not match `evil-example.com`), and
the longest matching wildcard wins. When no server names the host (or there is no host), the
`default_server` on the port answers, else the first server on it.
Source: nginx documentation, `server_name`, "How nginx processes a request". primary-spec -/
def R24_server_choice : Prop :=
  ∀ (servers : List Server) (port : Nat),
    (∀ host s, selectServer servers port host = some s →
      s ∈ servers ∧ s.listens.any (·.port == port) = true) ∧
    (∀ h s, s ∈ serversOn servers port → h ∈ s.names →
      ∃ s', selectServer servers port (some h) = some s' ∧ h ∈ s'.names) ∧
    (∀ h s, bestWildcard h (serversOn servers port) = some s →
      s ∈ serversOn servers port ∧
        ∃ p ∈ s.names, (p.head? = some 42 ∨ p.head? = some 46) ∧ nameMatches p h = true) ∧
    (∀ h s, bestWildcard h (serversOn servers port) = some s →
      ∀ s' ∈ serversOn servers port, wildScore h s' ≤ wildScore h s) ∧
    (∀ dom host, nameMatches (b!"*." ++ dom) host = true → ∃ p, host = p ++ (46 :: dom)) ∧
    (∀ host, (∀ h, host = some h →
        (∀ s ∈ serversOn servers port, h ∉ s.names) ∧ bestWildcard h (serversOn servers port) = none) →
      selectServer servers port host =
        ((serversOn servers port).find? (·.listens.any fun l => l.port == port && l.default) <|>
          (serversOn servers port).head?))

end LeanNginxSpec
