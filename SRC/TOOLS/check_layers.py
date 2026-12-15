#!/usr/bin/env python3
"""Check the one-way imports of the VeriApps layout:
CODE imports only CODE; SPECS imports CODE and SPECS; PROOFS imports anything.
Also checks that no CODE module (what lnginx is built from) imports Mathlib or LeanTLSMath or
uses unsafe code or @[implemented_by], that its only @[extern] functions are the two listed in
EXTERN_OK (the C in SRC/NATIVE/reuseport.c), and that every .lean file under SRC/LEAN is in one
of the three layers. Dependencies (LeanTLS, lean-zip) are imported by module name. Left out: the
VeriApps Challenge (SRC/LEAN/SPEC, the claims Lean's Comparator checks, written `:= sorry`, part of
no library), its project's lakefile.lean, and Lake's build folder .lake.

    python3 SRC/TOOLS/check_layers.py
"""
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
LEAN = ROOT / "SRC" / "LEAN"
LAYERS = ["CODE", "SPECS", "PROOFS"]
MAY = {"CODE": {"CODE"}, "SPECS": {"CODE", "SPECS"}, "PROOFS": {"CODE", "SPECS", "PROOFS"}}
BACKDOOR = re.compile(r"@\[\s*extern|implemented_by|\bunsafe\b|unsafeCast|unsafeBaseIO|unsafeIO")
EXTERN = re.compile(r'@\[\s*extern\s+"([^"]+)"\s*\]')
# The foreign functions CODE may declare, all defined in SRC/NATIVE/reuseport.c.
EXTERN_OK = {"lnginx_tcp_abort", "lnginx_tcp_bind_reuseport"}
EXTERNAL = ("Init", "Std", "Lean", "LeanTLS", "Zip", "ZipCommon")
IMPORT = re.compile(r"^\s*(?:public\s+)?import\s+((?:[^\s«]|«[^»]*»)+)", re.M)


def modname(rel: Path) -> str:
    return ".".join(rel.with_suffix("").parts)


def challenge(rel: Path) -> bool:
    return rel.parts in (("SPEC", "Challenge.lean"), ("lakefile.lean",)) or rel.parts[:2] == ("SPEC", "Challenge")


def main() -> int:
    where, errors = {}, []
    sources = sorted(f for d in LEAN.iterdir() if d.name != ".lake"
                     for f in (d.rglob("*.lean") if d.is_dir() else [d]) if f.suffix == ".lean")
    for f in sources:
        rel = f.relative_to(LEAN)
        if challenge(rel):
            continue
        if rel.parts[0] not in LAYERS:
            errors.append(f"{rel}: not under CODE, SPECS or PROOFS")
            continue
        m = modname(Path(*rel.parts[1:]))
        if m in where:
            errors.append(f"module {m} is in both {where[m]} and {rel.parts[0]}")
        where[m] = rel.parts[0]
    for f in sources:
        rel = f.relative_to(LEAN)
        layer = rel.parts[0]
        if layer not in LAYERS:
            continue
        text = f.read_text(encoding="utf-8")
        if layer == "CODE":
            for i, line in enumerate(text.splitlines(), 1):
                code = line.split("--", 1)[0]
                ext = EXTERN.fullmatch(code.strip())
                if ext and ext.group(1) in EXTERN_OK:
                    continue
                if BACKDOOR.search(code):
                    errors.append(f"{rel}:{i}: unsafe/extern/implemented_by in CODE: {line.strip()}")
        for imp in IMPORT.findall(text):
            imp = imp.replace("«", "").replace("»", "")
            if layer == "CODE" and (imp.startswith("Mathlib") or imp.startswith("LeanTLSMath")):
                errors.append(f"{rel}: CODE imports {imp}")
                continue
            target = where.get(imp)
            if target is None:
                if imp.split(".")[0] in EXTERNAL or (layer != "CODE" and imp.startswith("Mathlib")):
                    continue
                errors.append(f"{rel}: imports {imp}, which is not a module of this repository")
            elif target not in MAY[layer]:
                errors.append(f"{rel}: {layer} imports {imp} from {target}")
    for e in errors:
        print("check_layers:", e, file=sys.stderr)
    if errors:
        return 1
    counts = {l: sum(1 for v in where.values() if v == l) for l in LAYERS}
    print(f"check_layers: ok ({counts['CODE']} CODE, {counts['SPECS']} SPECS, {counts['PROOFS']} PROOFS modules; "
          "CODE imports no SPECS, PROOFS or Mathlib and has no unsafe/implemented_by and only the listed "
          f"externs {sorted(EXTERN_OK)}; "
          "SPECS imports no PROOFS)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
