import Lake
open Lake DSL System

package leannginx where
  version := v!"0.1.0"

-- TLS 1.3 (client and server). Pinned commit; the server side was added for leannginx.
require leantls from git "https://github.com/Beneficial-AI-Foundation/leantls" @
  "4e8c4a3697157679c5924c07eca34a237cd62490"

-- Verified DEFLATE/gzip (gzip_decompressSingle_compress: decompress ∘ compress = id).
-- Pinned commit targets Lean 4.35, hence this package's toolchain.
require «lean-zip» from git "https://github.com/kim-em/lean-zip" @
  "2f7a63f38195bc667a926881b55d10c9f8a88eeb"

/-! Three layers (see AGENTS.md):
* `CODE`  – the implementation: the pure, specified layer (`CODE.LeanNginx.*`) and the IO shell
  (`CODE.Main`, the `lnginx` executable). Imports neither SPEC nor PROOF.
* `SPEC`  – the requirements R1–R33 as `def … : Prop` with their English, and the vocabulary used
  only to state them. Imports CODE only.
* `PROOF` – one theorem per requirement, typed by its spec, and everything that exists only to
  prove them (lemmas, the specification suites `Spec*.lean` with their conformance vectors,
  Drepper's SHA-256-crypt vector, the axiom audit).

The libraries are the default targets: VeriLib's probe-lean loads them into one environment.
Build the server binary with `lake build lnginx`; it is built from CODE only. -/

@[default_target]
lean_lib CODE where
  roots := #[`CODE.LeanNginx]
  globs := #[.andSubmodules `CODE.LeanNginx]

@[default_target]
lean_lib SPEC where
  roots := #[`SPEC.LeanNginxSpec]
  globs := #[.andSubmodules `SPEC.LeanNginxSpec]

@[default_target]
lean_lib PROOF where
  roots := #[`PROOF.LeanNginxProofs]
  globs := #[.andSubmodules `PROOF.LeanNginxProofs, .submodules `PROOF.LeanNginx]

-- SO_REUSEPORT bind for the worker processes: project-local stopgap until Std.Async has it
-- (leanprover/lean4#16687). Tied to the Lean v4.35 runtime internals; see c/reuseport.c.
-- `-g0` and no absolute paths: the object is the same wherever the tree is built.
input_file reuseport.c where
  path := "c" / "reuseport.c"
  text := true

target reuseport.o pkg : FilePath := do
  let srcJob ← reuseport.c.fetch
  let oFile := pkg.buildDir / "c" / "reuseport.o"
  buildLeanO oFile srcJob #[] (#["-O2", "-g0"] ++ if Platform.isWindows then #[] else #["-fPIC"])

extern_lib libreuseport pkg := do
  let o ← reuseport.o.fetch
  buildStaticLib (pkg.staticLibDir / nameToStaticLib "reuseport") #[o]

-- The web server: lnginx [-p PREFIX] [-c CONF] [-t] [-v]
lean_exe lnginx where
  root := `CODE.Main
