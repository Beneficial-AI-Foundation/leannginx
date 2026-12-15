import LeanNginx.ShellModel
import LeanNginx.Vocab.Proofs.Config
import LeanNginx.Vocab.Proofs.Core
import LeanNginx.Vocab.Proofs.Frame
import LeanNginx.Vocab.Proofs.Limit
import LeanNginx.Vocab.Proofs.Loop
import LeanNginx.Vocab.Proofs.RegexRepeat
import LeanNginx.Vocab.Proofs.Route
import LeanNginx.Vocab.Proofs.Serve
import LeanNginx.Vocab.SpecChallenge
import LeanNginx.Vocab.SpecCond
import LeanNginx.Vocab.SpecConfig
import LeanNginx.Vocab.SpecConfigText
import LeanNginx.Vocab.SpecFeat2
import LeanNginx.Vocab.SpecGrammar
import LeanNginx.Vocab.SpecRfc2
import LeanNginx.Vocab.SpecRfc3
import LeanNginx.Vocab.SpecRouting
import LeanNginx.Vocab.SpecShell
import LeanNginx.Vocab.SpecShellConn
import LeanNginx.Vocab.SpecShellLimit
import LeanNginx.Vocab.SpecShellProxy
import LeanNginx.Vocab.SpecTls
import LeanNginxSpec.SECONDARY_SPECS.ConditionalRequests
import LeanNginxSpec.SECONDARY_SPECS.Configuration
import LeanNginxSpec.SECONDARY_SPECS.Connections
import LeanNginxSpec.SECONDARY_SPECS.DirectoryListings
import LeanNginxSpec.SECONDARY_SPECS.FileAccess
import LeanNginxSpec.SECONDARY_SPECS.GzipRoundTrip
import LeanNginxSpec.SECONDARY_SPECS.HTTPS
import LeanNginxSpec.SECONDARY_SPECS.HeaderInjection
import LeanNginxSpec.SECONDARY_SPECS.Locations
import LeanNginxSpec.SECONDARY_SPECS.PasswordsAndAccessRules
import LeanNginxSpec.SECONDARY_SPECS.Redirects
import LeanNginxSpec.SECONDARY_SPECS.Regex
import LeanNginxSpec.SECONDARY_SPECS.RequestParsing
import LeanNginxSpec.SECONDARY_SPECS.RequestSmuggling
import LeanNginxSpec.SECONDARY_SPECS.ResourceLimits
import LeanNginxSpec.SECONDARY_SPECS.Responses
import LeanNginxSpec.SECONDARY_SPECS.ReverseProxy
import LeanNginxSpec.SECONDARY_SPECS.ServingFiles
import LeanNginxSpec.SECONDARY_SPECS.VirtualHosts
import LeanNginxSpec.SPECS_FOR_HUMANS.Correctness.ConditionalRequests
import LeanNginxSpec.SPECS_FOR_HUMANS.Correctness.Configuration
import LeanNginxSpec.SPECS_FOR_HUMANS.Correctness.Locations
import LeanNginxSpec.SPECS_FOR_HUMANS.Correctness.RequestParsing
import LeanNginxSpec.SPECS_FOR_HUMANS.Correctness.Responses
import LeanNginxSpec.SPECS_FOR_HUMANS.Correctness.ReverseProxy
import LeanNginxSpec.SPECS_FOR_HUMANS.Correctness.ServingFiles
import LeanNginxSpec.SPECS_FOR_HUMANS.Correctness.VirtualHosts
import LeanNginxSpec.SPECS_FOR_HUMANS.«Privacy & Security».Configuration
import LeanNginxSpec.SPECS_FOR_HUMANS.«Privacy & Security».DirectoryListings
import LeanNginxSpec.SPECS_FOR_HUMANS.«Privacy & Security».FileAccess
import LeanNginxSpec.SPECS_FOR_HUMANS.«Privacy & Security».HTTPS
import LeanNginxSpec.SPECS_FOR_HUMANS.«Privacy & Security».HeaderInjection
import LeanNginxSpec.SPECS_FOR_HUMANS.«Privacy & Security».PasswordsAndAccessRules
import LeanNginxSpec.SPECS_FOR_HUMANS.«Privacy & Security».Redirects
import LeanNginxSpec.SPECS_FOR_HUMANS.«Privacy & Security».RequestSmuggling
import LeanNginxSpec.SPECS_FOR_HUMANS.«Privacy & Security».ReverseProxy
import LeanNginxSpec.SPECS_FOR_HUMANS.Stability.Connections
import LeanNginxSpec.SPECS_FOR_HUMANS.Stability.Regex
import LeanNginxSpec.SPECS_FOR_HUMANS.Stability.ResourceLimits
import LeanNginxSpec.Vocabulary
/-!
# LeanNginxSpec (SPECS): what leannginx promises

* `LeanNginxSpec/SPECS_FOR_HUMANS/<category>/<topic>.lean` – the primary specs, each a `def … : Prop`
  after a PRIMARY SPEC docstring in plain English; `specs.csv` at the repository root is
  generated from them (`python3 SRC/TOOLS/specs_csv.py --output specs.csv`).
* `LeanNginxSpec/SECONDARY_SPECS/<topic>.lean` – the requirements R1–R76, each stated in full as a
  `def … : Prop` after a SECONDARY SPEC docstring; every primary spec is the conjunction of
  some of them.
* `LeanNginx/Vocab/*`, `LeanNginx/ShellModel` – the definitions they are stated in.

SPECS imports CODE only. The proofs, one per spec and under the spec's name, are in
`SRC/LEAN/PROOFS/LeanNginxProofs`.
-/
