#!/usr/bin/env python3
"""Generate specs.csv from the primary specs in SRC/LEAN/SPECS/**/SPECS_FOR_HUMANS.

    python3 SRC/TOOLS/specs_csv.py --output specs.csv   # regenerate
    python3 SRC/TOOLS/specs_csv.py --check              # fail if specs.csv is stale

Columns: Folder, Topic, Description, Lean name. A category row fills only column 1, a topic
row only column 2, a spec row only columns 3 and 4; the first line is the header.

Each category is a folder of SPECS_FOR_HUMANS and each topic a .lean file in it. A spec is a
docstring that opens with `/--PRIMARY SPEC` on a line of its own, followed directly by
`def <name> : Prop`. The Lean name is the definition's name as written after `def`; the proof
has the same name in the proof namespace (LeanNginxSpec.<name> is proved by LeanNginxProofs.<name>),
so the short name finds exactly one theorem. Names must be unique across all primary specs.
Topics appear in the order of the category's optional ORDER file (one topic per line), then
alphabetically. The tool stops with an error if a required category is missing or a docstring is malformed.
"""
import argparse
import csv
import io
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
SPECS = ROOT / "SRC" / "LEAN" / "SPECS"
REQUIRED = ["Privacy & Security", "Stability", "Correctness"]
HEADER = ["Folder", "Topic", "Description", "Lean name"]

DOC_RE = re.compile(r"/--PRIMARY SPEC[ \t]*\n(?P<body>.*?)-/\s*\n(?P<after>[^\n]*)", re.S)
DEF_RE = re.compile(r"def\s+(?P<name>[^\s:]+)\s*:\s*Prop\b")
NS_RE = re.compile(r"^(namespace|end)\s+(\S+)\s*$", re.M)


class SpecError(Exception):
    pass


def namespace_at(text, pos):
    stack = []
    for m in NS_RE.finditer(text, 0, pos):
        if m.group(1) == "namespace":
            stack.extend(m.group(2).split("."))
        else:
            parts = m.group(2).split(".")
            if stack[-len(parts):] != parts:
                raise SpecError(f"`end {m.group(2)}` does not close an open namespace")
            del stack[-len(parts):]
    return ".".join(stack)


def specs_of(path):
    text = path.read_text(encoding="utf-8")
    rel = path.relative_to(ROOT)
    count = text.count("/--PRIMARY SPEC")
    out = []
    for m in DOC_RE.finditer(text):
        body = " ".join(m.group("body").split())
        if not body:
            raise SpecError(f"{rel}: empty PRIMARY SPEC docstring")
        d = DEF_RE.match(m.group("after").strip())
        if not d:
            line = text.count("\n", 0, m.start()) + 1
            raise SpecError(f"{rel}:{line}: PRIMARY SPEC docstring not followed by `def <name> : Prop`")
        namespace_at(text, m.start())  # checks the namespace structure
        out.append((body, d.group("name")))
    if len(out) != count:
        raise SpecError(f"{rel}: {count} `/--PRIMARY SPEC` markers but {len(out)} well-formed specs "
                        "(the marker must be alone on its line and the docstring closed by `-/`)")
    return out


def rows():
    roots = sorted(SPECS.glob("**/SPECS_FOR_HUMANS"))
    if len(roots) != 1:
        raise SpecError(f"expected one SPECS_FOR_HUMANS folder under {SPECS.relative_to(ROOT)}, found {len(roots)}")
    sfh = roots[0]
    cats = sorted(p.name for p in sfh.iterdir() if p.is_dir())
    missing = [c for c in REQUIRED if c not in cats]
    if missing:
        raise SpecError(f"missing required categories: {', '.join(missing)}")
    order = REQUIRED + [c for c in cats if c not in REQUIRED]
    out = [HEADER]
    for cat in order:
        topics = sorted((sfh / cat).glob("*.lean"))
        order_file = sfh / cat / "ORDER"
        if order_file.exists():
            wanted = [l.strip() for l in order_file.read_text(encoding="utf-8").splitlines() if l.strip()]
            unknown = [w for w in wanted if not (sfh / cat / f"{w}.lean").exists()]
            if unknown:
                raise SpecError(f"{order_file.relative_to(ROOT)} names missing topics: {', '.join(unknown)}")
            rank = {w: i for i, w in enumerate(wanted)}
            topics.sort(key=lambda t: (rank.get(t.stem, len(wanted)), t.stem))
        if not topics:
            raise SpecError(f"category {cat!r} has no topic files")
        out.append([cat, "", "", ""])
        for t in topics:
            specs = specs_of(t)
            if not specs:
                raise SpecError(f"{t.relative_to(ROOT)}: no PRIMARY SPEC")
            out.append(["", t.stem, "", ""])
            out.extend(["", "", desc, name] for desc, name in specs)
    names = [r[3] for r in out[1:] if r[3]]
    dup = sorted({n for n in names if names.count(n) > 1})
    if dup:
        raise SpecError(f"primary spec names used twice: {', '.join(dup)}")
    return out


def render(rs):
    buf = io.StringIO()
    csv.writer(buf, lineterminator="\n").writerows(rs)
    return buf.getvalue()


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    g = ap.add_mutually_exclusive_group(required=True)
    g.add_argument("--output", type=Path, help="write the csv here")
    g.add_argument("--check", action="store_true", help="fail if specs.csv at the root is stale")
    a = ap.parse_args()
    try:
        rs = rows()
    except SpecError as e:
        print(f"specs_csv: error: {e}", file=sys.stderr)
        return 2
    text = render(rs)
    n = sum(1 for r in rs[1:] if r[3])
    if a.output:
        a.output.write_text(text, encoding="utf-8")
        print(f"specs_csv: wrote {a.output} ({n} primary specs)")
        return 0
    target = ROOT / "specs.csv"
    if not target.exists() or target.read_text(encoding="utf-8") != text:
        print("specs_csv: specs.csv is stale; run: python3 SRC/TOOLS/specs_csv.py --output specs.csv",
              file=sys.stderr)
        return 1
    print(f"specs_csv: specs.csv is up to date ({n} primary specs)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
