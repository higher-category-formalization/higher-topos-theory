"""Print a review shortlist for a committed Book revision without editing files."""
import argparse
from collections import Counter
from dataclasses import dataclass
from pathlib import Path
import re
import subprocess
import sys
import tarfile

ROOT = Path(__file__).resolve().parents[1]
URL = "https://github.com/higher-category-formalization/higher-topos-theory/blob/"
IMPORT = re.compile(r"^(?:(?:public|private|meta) )*import (?:all )?([\w.']+)\s*$")
HEADING = re.compile(r"^/-! ### (.+?)(?: -/)?$")


@dataclass
class Module:
    path: str
    lines: int
    imports: set
    repeated: list
    sections: list

    @property
    def name(self):
        return self.path.removesuffix(".lean").replace("/", ".")


def scan(path, text):
    imports, seen, repeated, sections = set(), {}, [], []
    lines = text.splitlines()
    for i, line in enumerate(lines, 1):
        if m := IMPORT.fullmatch(line):
            imports.add(m[1])
            if line in seen:
                repeated.append((i, seen[line], m[1]))
            else:
                seen[line] = i
        if m := HEADING.fullmatch(line):
            sections.append((i, m[1]))
    return Module(path, len(lines), imports, repeated, sections)


def read(ref):
    sha = subprocess.check_output(["git", "rev-parse", "--verify", "--end-of-options",
                                   ref + "^{commit}"], cwd=ROOT, encoding="utf-8").strip()
    with subprocess.Popen(["git", "archive", sha, "HigherToposTheory"], cwd=ROOT,
                          stdout=subprocess.PIPE) as proc:
        with tarfile.open(fileobj=proc.stdout, mode="r|") as files:
            modules = [scan(f.name, files.extractfile(f).read().decode())
                       for f in files if f.isfile() and f.name.endswith(".lean")]
        proc.stdout.read()
        if proc.wait() or not modules:
            raise SystemExit("Missing Book sources")
    return sha, modules


def metrics(modules):
    return {"Modules": len(modules), "Lines including comments": sum(m.lines for m in modules),
            **{f"At least {n:,} lines": sum(m.lines >= n for m in modules)
               for n in (1000, 2000, 3000)},
            "Repeated import candidates": sum(len(m.repeated) for m in modules)}


def report(current, previous=None):
    sha, modules = current
    old = metrics(previous[1]) if previous else {}
    yield f"# HTT maintenance · {sha}\n"
    if previous:
        yield f"Compared with {previous[0]}.\n"
    yield "| Measure | Current | Change |"
    yield "|---|---:|---:|"
    for key, value in metrics(modules).items():
        change = f"{value-old[key]:+,}" if old else "—"
        yield f"| {key} | {value:,} | {change} |"
    yield "\n## Possible repeated imports\n"
    yield ("These are text matches. Even a nested block comment can look like an import. "
           "Verify both lines in the parsed Lean header before removing anything.\n")
    for m in modules:
        for line, first, name in m.repeated:
            yield f"- [{m.path} · {line}]({URL}{sha}/{m.path}#L{line}) matches line {first} · {name}"
    users = Counter(name for m in modules for name in m.imports)
    top = sorted(modules, key=lambda m: (-m.lines, m.path))[:15]
    for title, items in [("Longest modules", top),
                         ("Most apparent direct Book importers",
                          sorted(modules, key=lambda m: (-users[m.name], m.path))[:10])]:
        yield f"\n## {title}\n"
        yield "| Module | Lines | Importing files (text matches) |"
        yield "|---|---:|---:|"
        for m in items:
            yield f"| [{m.name}]({URL}{sha}/{m.path}) | {m.lines:,} | {users[m.name]} |"
    yield "\n## Reading paths\n"
    yield "Only headings starting with `/-! ### ` on a single line appear here.\n"
    for m in top[:2]:
        yield f"\n### {m.name}\n"
        for line, heading in m.sections:
            yield f"- [L{line}]({URL}{sha}/{m.path}#L{line}) · {heading}"
    yield ("\nScope covers HigherToposTheory/ only. Counts use single-line import text. "
           "Comments can resemble imports. Inspect scope and visibility before editing. "
           "File length and direct fan-in help estimate review cost. "
           "Neither measures proof quality, rebuild duration or transitive dependencies.")


if __name__ == "__main__":
    if not sys.stdout.isatty():
        sys.stdout.reconfigure(encoding="utf-8")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--ref", default="HEAD")
    parser.add_argument("--before")
    args = parser.parse_args()
    print(*report(read(args.ref), read(args.before) if args.before else None), sep="\n")
