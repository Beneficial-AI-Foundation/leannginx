# Secondary specs

None at present. The spec graph (`../../DEPENDENCIES.md`, from `SRC/TOOLS/SpecGraph.lean`) shows
that no requirement's proof uses another requirement's proof: all 33 are PRIMARY.

The lemmas the proofs use (`PROOF/LeanNginx/Proofs/*`) and the specification suites with their
conformance vectors (`PROOF/LeanNginx/Spec*.lean`, about 330 theorems, including Drepper's
SHA-256-crypt vector) are helpers in PROOF: they are proved on every build and pinned by the axiom
audit, but they are not separate specs. A requirement that comes to use another one's proof moves
here, marked `/--SECONDARY SPEC`.
