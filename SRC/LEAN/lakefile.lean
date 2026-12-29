/- Generated from the root lakefile.lean by SRC/TOOLS/make_challenge.py; do not edit.
The Lake project VeriLib certifies (SRC/LEAN, where SPEC/Challenge.lean is): the same libraries,
program and dependencies, with paths relative to this folder. Releases and CI build the root
project. The Challenge (SPEC/Challenge.lean, SPEC/Challenge/) is part of no library. -/
import Lake
open Lake DSL System

package leannginx where
  version := v!"1.0.0"

-- TLS 1.3 (client and server, RFC 9846). Pinned commit; the server side was added for leannginx.
-- LeanTLS requires Mathlib for its proof-only library LeanTLSMath; leannginx imports only LeanTLS
-- modules, which do not import Mathlib, so Mathlib is fetched but never built here.
require leantls from git "https://github.com/Beneficial-AI-Foundation/leantls" @
  "a103db5c5f8d81384c8cc1b0b5de23cc3a455be5"

-- Verified DEFLATE/gzip (gzip_decompressSingle_compress: decompress ∘ compress = id).
-- Beneficial-AI-Foundation/lean-zip, not kim-em/lean-zip: only the former has no `bv_decide` proof, so
-- that R22 rests on the three standard axioms. Its Lake project is in SRC/LEAN. The pinned commit
-- declares Lean 4.37 (no lean-zip commit declares 4.36). Three of the proofs used here need small
-- changes on 4.36: SRC/LEAN/patches/lean-zip-f5ee0f4-lean-v4.36.patch, applied to .lake/packages/lean-zip
-- by scripts/patch-deps.sh after `lake update --keep-toolchain` or a fresh clone (and by the release
-- recipe, SRC/packaging/linux/build-release.sh, to the pinned source archive).
require «lean-zip» from git "https://github.com/Beneficial-AI-Foundation/lean-zip" @
  "f5ee0f4cfc3cb0c229671ce0d9cf2a509e89ffc9" / "SRC/LEAN"

/-! The VeriApps layout (see CLAUDE.md). Every Lean file is under `SRC/LEAN`, in one of three
libraries; module names did not change when the files moved (`import LeanNginx.Serve` still
works). Each library lists its modules by name, so no module belongs to two libraries.

* `LeanNginx` (`SRC/LEAN/CODE`): the implementation, the pure layer and the shell, and the
  `lnginx` executable (`Main`). Imports neither SPECS nor PROOFS.
* `LeanNginxSpec` (`SRC/LEAN/SPECS`): what is promised. `LeanNginxSpec/SPECS_FOR_HUMANS` holds the
  primary specs (one folder per category, listed in `specs.csv`), `LeanNginxSpec/SECONDARY_SPECS`
  the requirements R1–R77 they are made of, and `LeanNginx/Vocab/*` and `LeanNginx/ShellModel`
  the definitions they are stated in. Imports CODE only.
* `LeanNginxProofs` (`SRC/LEAN/PROOFS`): the proofs. `LeanNginxProofs/*` proves each spec under its
  own name; `LeanNginx/Requirements.lean`, the specification suites `LeanNginx/Spec*.lean` and the
  lemmas `LeanNginx/Proofs/*` are what those proofs cite; `LeanNginx/Audit.lean` is the axiom audit.

The three libraries are the default targets: VeriLib's probe-lean loads them into one
environment. A fourth, `LeanNginxVectors` (also in `SRC/LEAN/PROOFS`), is no default target: the
kernel check of Drepper's SHA-256-crypt vector, built on demand. Build the server binary with `lake build lnginx`; it is built from CODE only. -/

@[default_target]
lean_lib LeanNginx where
  srcDir := "CODE"
  roots := #[]
  globs := #[
    .one `LeanNginx,
    .one `LeanNginx.Access,
    .one `LeanNginx.Auth,
    .one `LeanNginx.Bytes,
    .one `LeanNginx.Chunked,
    .one `LeanNginx.Config,
    .one `LeanNginx.Crypt,
    .one `LeanNginx.Http,
    .one `LeanNginx.Limit,
    .one `LeanNginx.Multipart,
    .one `LeanNginx.Prefix,
    .one `LeanNginx.Proxy,
    .one `LeanNginx.ProxyManners,
    .one `LeanNginx.Regex,
    .one `LeanNginx.RegexCap,
    .one `LeanNginx.Response,
    .one `LeanNginx.Route,
    .one `LeanNginx.Serve,
    .one `LeanNginx.Shell,
    .one `LeanNginx.TlsLink,
    .one `LeanNginx.Uri]

@[default_target]
lean_lib LeanNginxSpec where
  srcDir := "SPECS"
  roots := #[`LeanNginxSpec]
  globs := #[.one `LeanNginx.ShellModel, .submodules `LeanNginx.Vocab, .andSubmodules `LeanNginxSpec]

@[default_target]
lean_lib LeanNginxProofs where
  srcDir := "PROOFS"
  roots := #[`LeanNginxProofs]
  globs := #[
    .one `LeanNginx.Audit,
    .one `LeanNginx.Requirements,
    .one `LeanNginx.Spec,
    .one `LeanNginx.SpecAccess,
    .one `LeanNginx.SpecAccessExact,
    .one `LeanNginx.SpecAuthRegex,
    .one `LeanNginx.SpecCapture,
    .one `LeanNginx.SpecCertAddr,
    .one `LeanNginx.SpecChallenge,
    .one `LeanNginx.SpecChunked,
    .one `LeanNginx.SpecCond,
    .one `LeanNginx.SpecConfig,
    .one `LeanNginx.SpecConfigText,
    .one `LeanNginx.SpecConn,
    .one `LeanNginx.SpecCore,
    .one `LeanNginx.SpecFeat,
    .one `LeanNginx.SpecFeat2,
    .one `LeanNginx.SpecGrammar,
    .one `LeanNginx.SpecProxy2,
    .one `LeanNginx.SpecReqLine,
    .one `LeanNginx.SpecRfc,
    .one `LeanNginx.SpecRfc2,
    .one `LeanNginx.SpecRfc3,
    .one `LeanNginx.SpecRfc4,
    .one `LeanNginx.SpecRfc5,
    .one `LeanNginx.SpecRouting,
    .one `LeanNginx.SpecServe,
    .one `LeanNginx.SpecShell,
    .one `LeanNginx.SpecShellConn,
    .one `LeanNginx.SpecShellLimit,
    .one `LeanNginx.SpecShellProxy,
    .one `LeanNginx.SpecTls,
    .one `LeanNginx.SpecVhost,
    .submodules `LeanNginx.Proofs,
    .andSubmodules `LeanNginxProofs]

-- Drepper's `rounds=1000` SHA-256-crypt vector evaluated by the kernel (about 70 CPU-minutes):
-- not a default target, so neither `lake build` nor VeriLib's certificate builds it. R16 proves
-- `verifyCrypt` equal to Drepper's algorithm for every input; this library checks that algorithm
-- against Drepper's published output. Build: `lake build LeanNginxVectors`.
lean_lib LeanNginxVectors where
  srcDir := "PROOFS"
  roots := #[`LeanNginxVectors]
  globs := #[.andSubmodules `LeanNginxVectors]

-- SO_REUSEPORT bind for the worker processes: project-local stopgap until Std.Async has it
-- (leanprover/lean4#16687). Tied to the Lean v4.36 runtime internals; see SRC/NATIVE/reuseport.c.
input_file reuseport.c where
  path := ".." / "NATIVE" / "reuseport.c"
  text := true

target reuseport.o pkg : FilePath := do
  let srcJob ← reuseport.c.fetch
  let oFile := pkg.buildDir / "c" / "reuseport.o"
  buildLeanO oFile srcJob #[] (#["-O2"] ++ if Platform.isWindows then #[] else #["-fPIC"])

extern_lib libreuseport pkg := do
  let o ← reuseport.o.fetch
  buildStaticLib (pkg.staticLibDir / nameToStaticLib "reuseport") #[o]

-- The web server: lnginx [-p PREFIX] [-c CONF] [-t] [-v]
lean_exe lnginx where
  srcDir := "CODE"
  root := `Main
