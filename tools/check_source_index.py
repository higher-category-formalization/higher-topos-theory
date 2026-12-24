"""Compare the ledger's source metadata with the official April 2017 PDF."""

import csv
import hashlib
import re
import subprocess
import sys
from collections import defaultdict
from pathlib import Path

PDF_SHA256 = "58855f3a0ad6d9c470ded74a38938b9468927592e9ae1209bab6a068e67ede6e"
KINDS = (
    "Convention|Definition|Notation|Construction|Lemma|Proposition|Theorem|"
    "Corollary|Fact|Example|Counterexample|Remark|Warning|Variant"
)
HEADING = re.compile(
    rf"^ *({KINDS}) +((?:[1-7]|A)\.\d+\.\d+\.\d+)(?:\.(?!\d)| *\()",
    re.MULTILINE,
)

LEDGER = Path(__file__).resolve().parents[1] / "docs" / "ledger.csv"
SOURCE_FIELDS = ("ref", "kind", "subsection", "pdf_page", "printed_page")
STATUSES = {"reused", "proved", "planned", "blocked", "refuted"}


def reference_key(ref):
    return tuple(8 if part == "A" else int(part) for part in ref.split("."))


def source_rows(pdf):
    if hashlib.sha256(pdf).hexdigest() != PDF_SHA256:
        raise SystemExit("The input does not match the April 2017 HTT checksum.")

    text = subprocess.run(
        ["pdftotext", "-layout", "-", "-"], input=pdf, capture_output=True, check=True
    ).stdout.decode()
    candidates = defaultdict(list)
    for page, content in enumerate(text.split("\f"), 1):
        for kind, ref in HEADING.findall(content):
            candidates[ref].append((page, kind))

    rows = []
    for ref in sorted(candidates, key=reference_key):
        # The earlier hit for this reference is a citation. The heading is on p. 779.
        page, kind = candidates[ref][0] if ref != "7.3.2.10" else candidates[ref][-1]
        rows.append((ref, kind, ref.rsplit(".", 1)[0], str(page), str(page - 18)))
    return rows


def read_ledger(file):
    reader = csv.reader(file)
    header = next(reader, [])
    if header != [*SOURCE_FIELDS, "status", "lean_declarations", "notes"]:
        raise SystemExit("Expected the eight canonical ledger columns in order.")
    ledger = []
    for number, fields in enumerate(reader, start=2):
        if len(fields) != len(header):
            ref = fields[0] if fields else "<empty>"
            raise SystemExit(
                f"Ledger row {number} ({ref}): expected {len(header)} fields, got {len(fields)}."
            )
        row = dict(zip(header, fields))
        if row["status"] not in STATUSES:
            raise SystemExit(f"Ledger row {number}: unknown status {row['status']!r}.")
        if row["status"] == "refuted" and not row["notes"].strip():
            raise SystemExit(f"Ledger row {number}: refuted item needs counterexample notes.")
        ledger.append(row)
    return ledger


def main():
    if len(sys.argv) != 2:
        raise SystemExit("Usage: python3 tools/check_source_index.py <pdf filename or ->")
    pdf = sys.stdin.buffer.read() if sys.argv[1] == "-" else Path(sys.argv[1]).read_bytes()
    rows = source_rows(pdf)
    with LEDGER.open(newline="", encoding="utf-8") as file:
        ledger = read_ledger(file)
    metadata = [tuple(row[field] for field in SOURCE_FIELDS) for row in ledger]
    if metadata != rows:
        raise SystemExit("The extracted source metadata differs from docs/ledger.csv.")
    if len(rows) != 1730:
        raise SystemExit(f"Unexpected item count: {len(rows)}.")
    if any(
        row["status"] in {"reused", "proved"} and not row["lean_declarations"]
        for row in ledger
    ):
        raise SystemExit("A verified row lacks a Lean declaration.")
    print(f"Verified {len(rows)} numbered items against the official PDF.")


if __name__ == "__main__":
    main()
