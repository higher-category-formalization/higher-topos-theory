"""Print partial work and time-sensitive handoffs. No ledger edits or promotions.

Run python3 -m tools.ledger_handoffs [--live] [--ref origin/main] [--compare HEAD]
in the Book root. --live resolves explicit Book PR references via GitHub CLI.
"""
import argparse
from collections import Counter
import csv
from functools import cache
import html
import io
import json
import re
import subprocess
import sys

from tools.check_source_index import read_ledger

BOOK = "higher-category-formalization/higher-topos-theory"
URL = "https://github.com/" + BOOK
PENDING = re.compile(
    r"\b(?:not (?:yet )?(?:mounted )?on main|not (?:yet )?merged|unmerged|"
    r"until .{1,140}?mounted on main|awaiting (?:merge|review)|pending review|"
    r"not (?:yet )?implemented)\b", re.I)
PR = re.compile(r"(?:\bBook\s*#|(?<![\w/-])(?:higher-category-formalization/)?"
                r"higher-topos-theory#|https://github.com/" + BOOK + r"/pull/)(\d+)\b", re.I)
GAP = re.compile(
    r"\b(?:missing|remains?|pending|still|kept planned|only|conditional|open|"
    r"not (?:yet )?(?:proved|formalized|implemented|covered)|unproved|requires?)\b", re.I)
COLUMNS = ["proved", "reused", "planned with names", "planned without names", "blocked", "refuted"]


def snapshot(ref):
    sha = subprocess.check_output(
        ["git", "rev-parse", "--verify", "--end-of-options", ref + "^{commit}"], encoding="utf-8").strip()
    src = subprocess.check_output(["git", "show", sha + ":docs/ledger.csv"], encoding="utf-8")
    rows = read_ledger(io.StringIO(src))
    if not rows or len({r["ref"] for r in rows}) != len(rows):
        raise SystemExit("Expected a nonempty ledger with unique references.")
    reader = csv.reader(io.StringIO(src))
    next(reader)
    for row in rows:
        row["_line"] = reader.line_num + 1
        if not re.fullmatch(r"(?:[1-7]|A)\.\d+\.\d+\.\d+", row["ref"]):
            raise SystemExit(f"Invalid ledger reference on line {row['_line']}.")
        if row["status"] in {"proved", "reused"} and not has_declaration(row):
            raise SystemExit(f"Missing Lean declaration for {row['ref']}.")
        next(reader)
    return sha, rows


def has_declaration(row):
    return any(name.strip() for name in row["lean_declarations"].split("|"))


def bucket(row):
    if row["status"] == "planned":
        return "planned with names" if has_declaration(row) else "planned without names"
    return row["status"]


@cache
def lookup(number):
    try:
        info = json.loads(subprocess.check_output(
            ["gh", "pr", "view", number, "--repo", BOOK, "--json",
             "state,mergedAt,baseRefName,mergeCommit"], timeout=15, stderr=subprocess.PIPE))
        state, base = info["state"], info["baseRefName"]
        if state not in ("OPEN", "CLOSED", "MERGED") or not isinstance(base, str) or not base:
            return "lookup unavailable"
        if state == "MERGED" and base == "main":
            commit = info["mergeCommit"]
            oid = commit["oid"] if commit else "unknown"
            return "merged to main " + info["mergedAt"] + " · " + oid
        return state + " into " + plain(base)
    except (OSError, subprocess.SubprocessError, ValueError, KeyError, TypeError):
        return "lookup unavailable"


def sentences(notes):
    # Keep numbered HTT references and qualified Lean names intact.
    return re.split(r"(?<=[.!?])\s+", notes.strip())


def handoffs(rows, live):
    for row in rows:
        for sentence in sentences(row["notes"]):
            if PENDING.search(sentence):
                numbers = sorted(set(PR.findall(sentence)))
                states = [f"[#{n}]({URL}/pull/{n}) " + (lookup(n) if live else "unchecked")
                          for n in numbers]
                yield row, sentence, ", ".join(states) or "No explicit Book PR in this sentence"


def plain(value):
    return html.escape(value).replace("|", "&#124;").replace("\n", " ").replace(chr(96), "&#96;")


def report(sha, rows, live=False, other=None):
    def item(row):
        return f"[{row['ref']}]({URL}/blob/{sha}/docs/ledger.csv#L{lines[row['ref']]})"

    lines = {r["ref"]: r["_line"] for r in rows}
    counts = Counter(map(bucket, rows))
    done = counts["proved"] + counts["reused"]
    yield f"# HTT Book · {sha}\n"
    yield f"**{done}/{len(rows)} ({done/len(rows):.1%})** proved or reused. All tracked rows remain in the denominator."
    yield "\n| Chapter | " + " | ".join(COLUMNS) + " |"
    yield "|---|" + "---:|" * len(COLUMNS)
    for ch in dict.fromkeys(r["ref"].split(".")[0] for r in rows):
        c = Counter(bucket(r) for r in rows if r["ref"].startswith(ch + "."))
        yield f"| {ch} | " + " | ".join(str(c[k]) for k in COLUMNS) + " |"
    yield "| Total | " + " | ".join(str(counts[k]) for k in COLUMNS) + " |"
    yield "\n## Time-sensitive wording\n"
    yield ("Compare the quoted text with the linked PR and the exact revision. "
           "A merge may postdate the snapshot or prove only a restricted case. "
           "No automatic change to status, evidence or ownership follows.\n")
    changed = {}
    if other:
        yield f"Comparison revision · {other[0]}\n"
        changed = {r["ref"]: r for r in other[1]}
    for row, sentence, state in handoffs(rows, live):
        hint = ""
        if other:
            new = changed.get(row["ref"])
            if not new:
                hint = " · row missing in comparison"
            elif sentence not in new["notes"]:
                hint = " · wording absent in comparison (" + bucket(new) + ")"
        yield f"- {item(row)} · {state}{hint} — {plain(sentence)}"
    yield "\n## Planned rows listing declarations\n"
    yield ("Names can point to definitions, variants or supporting results. "
           "The excerpts are search hints from the ledger. Read the linked note for full scope.\n")
    for r in rows:
        if bucket(r) == "planned with names":
            parts = sentences(r["notes"])
            excerpt = next((s for s in parts if PENDING.search(s)), None)
            excerpt = excerpt or next((s for s in parts if GAP.search(s)), r["notes"])
            yield f"- {item(r)} · {r['kind']} — {plain(excerpt) or 'No note recorded'}"


if __name__ == "__main__":
    if not sys.stdout.isatty():
        sys.stdout.reconfigure(encoding="utf-8")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--ref", default="HEAD")
    parser.add_argument("--compare")
    parser.add_argument("--live", action="store_true")
    args = parser.parse_args()
    print(*report(*snapshot(args.ref), args.live,
                  snapshot(args.compare) if args.compare else None), sep="\n")
