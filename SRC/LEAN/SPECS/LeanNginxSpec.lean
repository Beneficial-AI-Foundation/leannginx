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
/-!
# LeanNginxSpec (SPECS): what leannginx promises

* `LeanNginxSpec/SPECS_FOR_HUMANS/<category>/<topic>.lean` – the primary specs, each a `def … : Prop`
  after a PRIMARY SPEC docstring in plain English; `specs.csv` at the repository root is
  generated from them (`python3 SRC/TOOLS/specs_csv.py --output specs.csv`).
* `LeanNginxSpec/SECONDARY_SPECS/<topic>.lean` – the requirements R1–R75, each stated in full as a
  `def … : Prop` after a SECONDARY SPEC docstring; every primary spec is the conjunction of
  some of them.
* `LeanNginx/Vocab/*`, `LeanNginx/ShellModel` – the definitions they are stated in.

SPECS imports CODE only. The proofs, one per spec and under the spec's name, are in
`SRC/LEAN/PROOFS/LeanNginxProofs`.
-/
