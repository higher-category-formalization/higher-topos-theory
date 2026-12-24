"""Compare two Git trees without importing or executing the candidate's code."""

import argparse
import csv
import io
import os
from pathlib import Path
import re
import subprocess
import sys

LEDGER = "docs/ledger.csv"
COVERED = {"proved", "reused"}
CONTROLS = ("tests/AxiomAudit.lean", "tools/check_source_index.py", "tools/generate_root.py",
            "ci/fidelity.py", "tests/test_fidelity.py", "lakefile.toml", "lake-manifest.json",
            "lean-toolchain", ".github/workflows/")
DECL = re.compile(r"^(?:@\[.*?\]\s+)?(?:(?:private|protected|noncomputable|public)\s+)*"
                  r"(def|abbrev|structure|class|inductive|theorem|lemma)\s+([^\s({\[:]+)")
SETTINGS = re.compile(r"^\s*(?:set_option\s+(?:maxHeartbeats|maxRecDepth|linter\.)"
                      r"|attribute\s+\[|axiom\s+|unsafe\s+|(?:scoped\s+)?instance\b)")


def git(*args):
    return subprocess.check_output(["git", *args]).decode("utf-8")


def blob(rev, path):
    return git("show", f"{rev}:{path}")


def ledger(source):
    reader = csv.DictReader(io.StringIO(source, newline=""), strict=True)
    # This script runs in isolation from the candidate checkout in pull requests.
    expected = ["ref", "kind", "subsection", "pdf_page", "printed_page", "status",
                "lean_declarations", "notes"]
    if reader.fieldnames != expected:
        raise ValueError("expected the eight canonical ledger columns in order")
    rows = {}
    for row in reader:
        ref = row["ref"]
        if not ref or ref in rows or None in row or None in row.values():
            raise ValueError(f"invalid or duplicate row at line {reader.line_num}")
        rows[ref] = row
    return rows


def ledger_diff(old, new):
    errors, review = [], []
    for ref, row in new.items():
        if row["status"] not in COVERED | {"refuted", "planned", "blocked"}:
            errors.append(f"{ref} unknown status")
        if row["status"] in COVERED and not row["lean_declarations"].strip(" |\t\n"):
            errors.append(f"{ref} missing declarations")
        if row["status"] == "refuted" and not row["notes"].strip():
            errors.append(f"{ref} missing counterexample notes")
        before = old.get(ref, {})
        status = before.get("status", "new")
        if status != row["status"]:
            if status == "refuted" and row["status"] in COVERED:
                errors.append(f"{ref} refuted → covered. Keep repairs separate or resolve the source dispute.")
            elif status == "refuted":
                review.append(f"{ref} refuted → {row['status']} — revisit the original counterexample")
            else:
                review.append(f"{ref} {status} → {row['status']}")
        elif row != before:
            review.append(f"{ref} recheck changed ledger evidence or metadata")
    for ref in old.keys() - new.keys():
        errors.append(f"{ref} source row removed")
    return errors, review


def diff_signals(patch):
    """Conservative prompts only. A line-oriented scan cannot parse Lean."""
    review = []
    removed = set()
    added = set()
    counts = {}
    for line in patch.splitlines():
        if line[:1] not in {"+", "-"}:
            continue
        match = DECL.match(line[1:])
        if match:
            kind, name = match.groups()
            if kind in {"theorem", "lemma"}:
                (added if line[0] == "+" else removed).add(name)
            elif line[0] == "+":
                counts[kind] = counts.get(kind, 0) + 1
        if line[0] == "+" and SETTINGS.match(line[1:]):
            review.append("inspect options, attributes, instances or trust changes")
    if removed - added:
        review.append(f"check callers of {len(removed - added)} removed or renamed theorem(s)")
    if removed & added:
        review.append(f"inspect edits to {len(removed & added)} existing theorem declaration line(s)")
    if counts:
        review.append("review added or edited definition lines " +
                      ", ".join(f"{k} × {v}" for k, v in sorted(counts.items())))
    return list(dict.fromkeys(review))


# Selected source boundaries. Keep these selectors narrow and inspect upstream
# meanings and intermediate equivalences independently when dependencies change.
WATCH = {
    "Chapter1/WeakContractibility": [
        ("4.1.3.1", "def", "IsWeaklyContractible"),
    ],
    "Chapter2/UndercategoryLeftFibration": [
        ("1.2.9.5 / 4.1.3.1", "def", "simplicialUndercategoryProjection"),
    ],
    "Chapter4/Cofinality": [
        ("4.1.1.1 / 4.1.3.1", "def", "IsCofinal"),
        ("4.1.3.1", "theorem", "isCofinal_terminalEndpoint"),
        ("4.1.3.1", "theorem", "not_isCofinal_initialEndpoint"),
    ],
    "Chapter4/QuillenTheoremA": [
        ("4.1.3.1", "theorem", "isCofinal_iff_isWeaklyContractible_pullback"),
    ],
    "Chapter2/SectionHomotopies": [
        ("2.1.2.11", "theorem", "isLeftAnodyne_of_section_fixedHomotopy"),
        ("2.1.2.11", "theorem", "exists_fiberwiseHomotopy_section_not_leftAnodyne"),
    ],
    "Chapter5/FilteredInitialFiber": [
        ("5.3.2.6", "theorem", "isWeaklyContractible_initialFiber_of_isCartesianFibration"),
        ("5.3.2.6", "theorem", "exists_isKappaFiltered_isCartesianFibration_initialFiber_not_kanComplex"),
    ],
}


def locate(source, kind, name):
    """Locate one simple watched declaration, tolerating wrapped attributes and names."""
    pattern = (r"^[ \t]*(?:@\[[^\]\n]*\]\s*)*" + re.escape(kind) +
               r"\s+" + re.escape(name) + r"(?=\s)")
    matches = list(re.finditer(pattern, source, re.M))
    if len(matches) != 1:
        return None
    start = matches[0].start()
    end = source.find("\n\n", matches[0].end())
    return start, len(source) if end < 0 else end


def excerpt(source, kind, name):
    """Read just the simple declarations listed above. Fail visibly on ambiguity."""
    span = locate(source, kind, name)
    if span is None:
        return None
    block = source[slice(*span)]
    if ":=" not in block:
        return None
    if kind == "theorem":
        block = block.split(":=", 1)[0]
    return " ".join(block.split())


def changed_boundaries(module, before, after):
    for ref, kind, name in WATCH[module]:
        old = excerpt(before, kind, name)
        new = excerpt(after, kind, name)
        if old is None or new is None or old != new:
            yield ref, name


def impact(base, head, paths):
    for module in WATCH:
        path = f"HigherToposTheory/{module}.lean"
        if path not in paths:
            continue

        def read(rev):
            return blob(rev, path) if git("ls-tree", rev, "--", path) else ""

        for ref, name in changed_boundaries(module, read(base), read(head)):
            yield f"HTT {ref} — recheck {name} and its callers (changed or unreadable)"
            # Search the base too, so deletion or renaming does not hide old uses.
            hits = set()
            for rev in (base, head):
                result = subprocess.run(["git", "grep", "-l", "-w", "-F", name, rev,
                                         "--", "HigherToposTheory/*.lean"],
                                        text=True, stdout=subprocess.PIPE)
                if result.returncode not in (0, 1):
                    result.check_returncode()
                hits.update(line.split(":", 1)[1] for line in result.stdout.splitlines())
            hits.discard(path)
            yield f"{name} — {len(hits)} other files with textual mentions across both trees"
            for hit in sorted(hits):
                yield f"{name} — inspect {hit}"


def compare(base, head):
    errors, review = ledger_diff(ledger(blob(base, LEDGER)), ledger(blob(head, LEDGER)))
    paths = git("diff", "--no-renames", "--name-only", "-z", base, head, "--").split("\0")
    review.extend(impact(base, head, paths))
    for path in sorted(filter(None, paths)):
        if path.startswith(CONTROLS):
            review.append(f"{path} — independently review changes to checks or dependencies")
        elif path.startswith(("HigherToposTheory/", "tests/", "Examples/")) and path.endswith(".lean"):
            patch = git("diff", "--no-ext-diff", "--no-renames", "-U0", base, head, "--", path)
            if path.startswith("tests/") and any(l.startswith("-") and not l.startswith("--- ")
                                                 for l in patch.splitlines()):
                review.append(f"{path} — confirm removed test lines still have coverage")
            review.extend(f"{path} — {signal}" for signal in diff_signals(patch))
    return errors, review


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("base")
    parser.add_argument("head", nargs="?", default="HEAD")
    args = parser.parse_args()
    base, head = [git("rev-parse", "--verify", "--end-of-options", r + "^{commit}").strip()
                  for r in (args.base, args.head)]
    errors, review = compare(base, head)
    lines = ["## Statement fidelity pilot", "", f"Compared `{base}` with `{head}`.",
             f"{len(errors)} ledger errors · {len(review)} review prompts.",
             "Source comparison only. Check Lean, the cited edition and the independent review separately."]
    for label, issues in (("ERROR", errors), ("REVIEW", review)):
        for issue in issues:
            safe = "".join(c if c.isprintable() and c not in "`<>@" else "?" for c in issue)
            lines.append(f"- **{label}** `{safe[:240]}`")
    print("\n".join(lines))
    if summary := os.getenv("GITHUB_STEP_SUMMARY"):
        Path(summary).write_text("\n".join(lines[:100]) +
                                 ("\n\nSee job log for all entries." if len(lines) > 100 else "") + "\n")
    return int(bool(errors))


if __name__ == "__main__":
    sys.exit(main())
