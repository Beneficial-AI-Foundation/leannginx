#!/usr/bin/env python3
"""Regenerate specs.csv (repository root) from the `/--PRIMARY SPEC` docstrings.
    python3 SRC/TOOLS/specs_csv.py            (from the repository root)
Folders in the order Security, Privacy, Stability, Correctness; topics in the order
SRC/LEAN/SPEC/LeanNginxSpec.lean imports them; specs in file order. Column C is the first
paragraph of the docstring (the plain-language one); column D the spec's Lean name."""
import csv, io, pathlib, re, sys

ROOT = pathlib.Path(__file__).resolve().parent.parent.parent
SPEC = ROOT / "SRC/LEAN/SPEC"
CATS = ["Security", "Privacy", "Stability", "Correctness"]
order = re.findall(r"^import SPEC\.LeanNginxSpec\.SPECS_FOR_HUMANS\.(\w+)\.(\w+)$",
                   (SPEC / "LeanNginxSpec.lean").read_text(encoding="utf-8"), re.M)
english = lambda g: (lambda w: w[0] + w[1:].lower())(re.sub(r"(?<!^)([A-Z])", r" \1", g))
out = io.StringIO()
w = csv.writer(out, lineterminator="\n")
w.writerow(["Folder", "Topic", "Specification description", "Lean name"])
for cat in CATS:
    w.writerow([cat, "", "", ""])
    files = [g for c, g in order if c == cat]
    on_disk = sorted(p.stem for p in (SPEC / "LeanNginxSpec/SPECS_FOR_HUMANS" / cat).glob("*.lean"))
    if sorted(files) != on_disk:
        sys.exit(f"{cat}: LeanNginxSpec.lean imports {sorted(files)}, the folder has {on_disk}")
    for g in files:
        text = (SPEC / "LeanNginxSpec/SPECS_FOR_HUMANS" / cat / f"{g}.lean").read_text(encoding="utf-8")
        w.writerow(["", english(g), "", ""])
        for m in re.finditer(r"/--PRIMARY SPEC\n(.*?)\n\n.*?-/\ndef (\w+)", text, re.S):
            w.writerow(["", "", " ".join(m.group(1).split()), m.group(2)])
(ROOT / "specs.csv").write_text(out.getvalue(), encoding="utf-8")
print(f"specs.csv: {out.getvalue().count(chr(10)) - 1} rows")
