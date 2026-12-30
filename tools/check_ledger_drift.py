"""Report headline docstrings whose item is not marked proved in the ledger.

A headline docstring opens with a bold run naming exactly one numbered item,
such as `/-- **HTT Lemma 1.2.3.4.**`. Citations later in a docstring, and bold
runs qualified as `**HTT Lemma 1.2.3.4(1).**` or `**HTT Lemma 1.2.3.4, first
assertion.**`, are not headlines. When a headlined item is not `proved`, either
update its ledger row or give the reason in the allowlist.
"""

import csv
import re
import sys
from pathlib import Path

KINDS = (
    "Convention|Definition|Notation|Construction|Lemma|Proposition|Theorem|"
    "Corollary|Fact|Example|Counterexample|Remark|Warning|Variant"
)
HEADLINE = re.compile(
    rf"/--\s*\*\*\s*\[?HTT\s+(?:{KINDS})\s+((?:[1-7]|A)(?:\.\d+){{3}})"
    r"(?:\]\([^)\s]*\))?\.?\s*\*\*"
)

ROOT = Path(__file__).resolve().parents[1]


def headlines(root):
    """Map each headlined reference to the `file:line` places that headline it."""
    found = {}
    for path in sorted((root / "HigherToposTheory").rglob("*.lean")):
        text = path.read_text(encoding="utf-8")
        for match in HEADLINE.finditer(text):
            line = text.count("\n", 0, match.start()) + 1
            place = f"{path.relative_to(root).as_posix()}:{line}"
            found.setdefault(match.group(1), []).append(place)
    return found


def read_allowlist(file):
    reader = csv.reader(file)
    if next(reader, []) != ["ref", "reason"]:
        raise SystemExit("The allowlist header must be ref,reason.")
    allowlist = {}
    for number, fields in enumerate(reader, start=2):
        if len(fields) != 2 or not fields[1].strip():
            raise SystemExit(f"Allowlist row {number}: expected a reference and a reason.")
        ref, reason = fields
        if ref in allowlist:
            raise SystemExit(f"Allowlist row {number}: {ref} is listed twice.")
        allowlist[ref] = reason
    return allowlist


def drift(found, statuses, allowlist):
    """Return the headlined references that are neither proved nor allowlisted."""
    return [
        ref for ref in sorted(found)
        if statuses.get(ref) != "proved" and ref not in allowlist
    ]


def main(root=ROOT):
    with (root / "docs" / "ledger.csv").open(newline="", encoding="utf-8") as file:
        statuses = {row["ref"]: row["status"] for row in csv.DictReader(file)}
    with (root / "tools" / "ledger_drift_allowlist.csv").open(
        newline="", encoding="utf-8"
    ) as file:
        allowlist = read_allowlist(file)
    found = headlines(root)
    for ref in allowlist:
        if ref not in found or statuses.get(ref) == "proved":
            print(f"Note: the allowlist entry for {ref} is no longer needed.")
    flagged = drift(found, statuses, allowlist)
    for ref in flagged:
        status = statuses.get(ref, "missing from the ledger")
        print(f"{ref} ({status}): {', '.join(found[ref])}")
    if flagged:
        raise SystemExit(
            f"{len(flagged)} headlined items are not proved in docs/ledger.csv. "
            "Update the ledger or tools/ledger_drift_allowlist.csv."
        )
    print(f"Checked {len(found)} headlined items against docs/ledger.csv.")


if __name__ == "__main__":
    if len(sys.argv) != 1:
        raise SystemExit("Usage: python3 tools/check_ledger_drift.py")
    main()
