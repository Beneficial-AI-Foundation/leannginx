import Lake
open Lake DSL System

package leannginx where
  version := v!"0.1.0"

-- TLS 1.3 (client and server, RFC 9846). Pinned commit; the server side was added for leannginx.
-- LeanTLS requires Mathlib for its proof-only library LeanTLSMath; leannginx imports only LeanTLS
-- modules, which do not import Mathlib, so Mathlib is fetched but never built here.
require leantls from git "https://github.com/Beneficial-AI-Foundation/leantls" @
  "a103db5c5f8d81384c8cc1b0b5de23cc3a455be5"

-- Verified DEFLATE/gzip (gzip_decompressSingle_compress: decompress ∘ compress = id).
-- Pinned commit declares Lean 4.35-rc2 (no lean-zip commit declares 4.36). Three of its proofs need
-- small changes on 4.36: patches/lean-zip-2f7a63f-lean-v4.36.patch, applied to .lake/packages/lean-zip
-- by scripts/patch-deps.sh after `lake update --keep-toolchain` or a fresh clone.
require «lean-zip» from git "https://github.com/kim-em/lean-zip" @
  "2f7a63f38195bc667a926881b55d10c9f8a88eeb"

-- The library only: VeriLib's probe-lean loads the default targets into one environment.
-- Build the server binary with `lake build lnginx`.
@[default_target]
lean_lib LeanNginx where
  globs := #[.one `LeanNginx, .submodules `LeanNginx]

-- SO_REUSEPORT bind for the worker processes: project-local stopgap until Std.Async has it
-- (leanprover/lean4#16687). Tied to the Lean v4.36 runtime internals; see c/reuseport.c.
input_file reuseport.c where
  path := "c" / "reuseport.c"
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
  root := `Main
