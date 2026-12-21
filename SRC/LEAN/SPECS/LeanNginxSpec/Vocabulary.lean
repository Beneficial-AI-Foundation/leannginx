import LeanNginx
import LeanNginx.ShellModel
import LeanNginx.Vocab.Drepper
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
import Zip.Native.Gzip
/-!
# The vocabulary of the specs

Everything the specs are stated in: the implementation (`LeanNginx`, CODE), the model of the
shell's effects (`LeanNginx.ShellModel`), the definitions written only to state requirements
(`LeanNginx.Vocab.*`, e.g. `nginxSelect`, nginx's location search written from its documentation,
or `ImfFixdate`, RFC 9110's date grammar), lean-zip's gzip encoder and decoder (R22) and, through
`LeanNginx.Vocab.SpecTls`, LeanTLS's model of a TLS connection (R73). The words are explained in
the module documentation of `SRC/LEAN/PROOFS/LeanNginx/Requirements.lean` ("Vocabulary").
-/
