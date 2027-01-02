"""Prepare a Staging notice. Operates on local commit objects, never checks out PR code."""
import argparse
from collections import defaultdict
import csv
from functools import cache, lru_cache
import io
import json
from pathlib import Path
import re
import subprocess
import sys

REPO = "higher-category-formalization/higher-topos-theory"
ROOT = Path(__file__).resolve().parents[1]
DECL = re.compile(
    r"^\s*(?:@\[[^\]]+\]\s*)*(?:(?:public|noncomputable|protected|unsafe|partial)\s+)*"
    r"(?:def|abbrev|theorem|lemma|structure|class|inductive|instance|opaque)\s+"
    r"([\w'.]+[!?]?)"
)


def git(*args, lines=None, raw=False):
    result = subprocess.check_output(["git", *args], cwd=ROOT, encoding="utf-8", input=lines)
    return result if raw else result.strip()


def commit(ref):
    return git("rev-parse", "--verify", "--end-of-options", ref + "^{commit}")


def stack_order(log, heads):
    """Parents before children. Preserve PRs pointing to the same commit."""
    by_sha = defaultdict(list)
    for p in heads:
        by_sha[p["headRefOid"]].append(p["number"])
    return [n for sha in log for n in sorted(by_sha[sha])]


def names(patch, prefix="+", namespace_edits=None):
    """Single-line declaration tokens as written, before namespace resolution."""
    found = defaultdict(set)
    path = None
    existing = False
    for line in patch.splitlines():
        if line.startswith("diff --git "):
            path = None
            existing = False
        elif line.startswith(("+++ b/", "--- a/")):
            path = line[6:]
            if line.startswith("--- a/"):
                existing = True
        elif line == "+++ /dev/null":
            path = None
        elif path and line.startswith(prefix) and (m := DECL.match(line[1:])):
            found[m[1]].add(path)
        elif (namespace_edits is not None and existing and path and line.startswith(("+", "-"))
              and re.match(r"^\s*namespace\s+", line[1:])):
            namespace_edits.add(path)
    return found


def diff(base, head):
    return git("diff", "--no-ext-diff", "--no-textconv", "--no-renames", "-U0",
               base, head, "--", "HigherToposTheory/*.lean")


def additions(base, head, namespace_edits=None):
    # A rename Old.x → New.x adds a name even though the last component is unchanged.
    patch = diff(base, head)
    removed = names(patch, "-")
    added = defaultdict(set)
    for token, paths in names(patch, namespace_edits=namespace_edits).items():
        if new := paths - removed[token]:
            added[token.rsplit(".", 1)[-1]].update(new)
    return dict(added)


def compare(batch, other):
    for name in sorted(batch.keys() & other.keys()):
        for a in sorted(batch[name] - other[name]):
            for b in sorted(other[name] - batch[name]):
                yield name, a, b


@cache
def outer_namespace(sha, path):
    """A triage hint only. Nested namespaces and section boundaries can differ."""
    source = git("show", sha + ":" + path)
    m = re.search(r"^namespace\s+([\w.']+)", source, re.MULTILINE)
    return m[1] if m else None


LEDGER = "docs/ledger.csv"
FIELDS = "ref kind subsection pdf_page printed_page status lean_declarations notes".split()


@lru_cache(maxsize=5)
def ledger(oid):
    """Compare complete CSV records by HTT reference, independently of order."""
    if not oid.strip("0"):
        return {}
    reader = csv.DictReader(io.StringIO(git("cat-file", "blob", oid, raw=True)), strict=True)
    if reader.fieldnames != FIELDS:
        raise SystemExit(f"Unexpected ledger header in {oid}.")
    rows = {}
    for row in reader:
        ref = row["ref"]
        if (not ref or ref in rows or None in row or None in row.values()
                or not row["status"]):
            raise SystemExit(f"Invalid or duplicate ledger row near line {reader.line_num} in {oid}.")
        rows[ref] = row
    return rows


def changes(left, right, *paths):
    """File identity includes mode. Split the shared ledger into logical rows."""
    raw = git("diff", "--raw", "-z", "--no-renames", "--no-abbrev",
              "--no-ext-diff", "--no-textconv", left, right, "--", *paths, raw=True)
    fields = iter(raw.split("\0")[:-1])
    for header in fields:
        path = next(fields)
        mode, new_mode, old, new, _ = header[1:].split()
        if path != LEDGER or mode != new_mode:
            yield (path, ""), (old, new, mode, new_mode)
        if path == LEDGER:
            before, after = ledger(old), ledger(new)
            for ref in before.keys() | after.keys():
                if before.get(ref) != after.get(ref):
                    yield (path, ref), (before.get(ref), after.get(ref))


# This small lexer is deliberately limited to the module header. It is not
# a Lean parser: the report is a visibility review prompt, not validation.
HEADER_TOKEN = re.compile(
    r"\s+|--[^\n]*|/-|(?:[\w'!?]+|«[^»]*»)(?:\.(?:[\w'!?]+|«[^»]*»))*"
)
BLOCK_COMMENT = re.compile(r"/-|-/")


def header_tokens(source):
    """Yield non-comment header tokens with their original 1-based line numbers."""
    pos, line = 0, 1
    while match := HEADER_TOKEN.match(source, pos):
        token = match[0]
        end = match.end()
        if token == "/-":
            depth = 1
            for mark in BLOCK_COMMENT.finditer(source, end):
                depth += 1 if mark[0] == "/-" else -1
                if not depth:
                    end = mark.end()
                    break
            else:
                return  # unterminated comment: no live tokens follow
        elif not token.isspace() and not token.startswith("--"):
            yield token, line
        line += source.count("\n", pos, end)
        pos = end


def private_imports(source):
    """Map literal import-all targets to their first import-keyword line."""
    tokens = iter(header_tokens(source))

    def take():
        return next(tokens, ("", 0))

    token, line = take()
    if token == "module":
        token, line = take()
    if token == "prelude":
        token, line = take()
    found = {}
    while token:
        if token == "public":
            token, line = take()
        if token == "meta":
            token, line = take()
        if token != "import":
            break
        import_line = line
        token, line = take()
        if token == "all":
            target, _ = take()
            if not target:
                break
            found.setdefault(target, import_line)
        elif not token:
            break
        token, line = take()
    return found


def new_private_imports(base, candidate, skipped=None):
    """Compare per-file direct private-scope edges in the exact production delta."""
    # Restrict the raw diff itself: in scoped replay, unrelated ledger rows
    # must not become a new prerequisite for this report-only diagnostic.
    try:
        production = sorted(changes(base, candidate, "HigherToposTheory.lean",
                                    ":(glob)HigherToposTheory/**/*.lean"))
    except (UnicodeDecodeError, subprocess.CalledProcessError):
        if skipped is not None:
            skipped.append(None)  # the production file listing itself is unavailable
        return
    for (path, ref), delta in production:
        if ref or not (path == "HigherToposTheory.lean" or
                       (path.startswith("HigherToposTheory/") and path.endswith(".lean"))):
            continue
        old, new, mode, new_mode = delta
        if new_mode not in {"100644", "100755"}:
            continue  # deleted or not a regular Lean source file
        try:
            before = (private_imports(git("cat-file", "blob", old, raw=True))
                      if mode in {"100644", "100755"} else {})
            after = private_imports(git("cat-file", "blob", new, raw=True))
        except (UnicodeDecodeError, subprocess.CalledProcessError):
            if skipped is not None:
                skipped.append(path)
            continue  # a report-only warning cannot validate unreadable source
        for target in sorted(after.keys() - before.keys()):
            yield path, target, after[target]


def private_import_warnings(base, candidate):
    yield "\n## Newly added private-scope imports (report only)"
    yield ("\nThis section compares the complete production Lean file delta from this base to this "
           "candidate, including during scoped review replay. These file-local "
           "header edges may expose additional private names; they are not defect "
           "verdicts. Previous transitive visibility is not assessed. Check affected "
           "clients and justify new edges. Intended imports are still reported; "
           "the absence of a particular edge or an empty list does not "
           "establish a native build pass.")
    skipped = []
    edges = list(new_private_imports(base, candidate, skipped))
    if None in skipped:
        yield "\nCould not list changed production Lean files; review private-scope imports manually."
    elif not edges:
        yield "\nNo newly added import-all targets found in scanned production Lean files."
    else:
        yield "\n| Production file | New import-all target | Candidate line |"
        yield "|---|---|---|"
        for path, target, line in edges:
            yield f"| {code_span(path)} | {code_span(target)} | L{line} |"
    unreadable = [path for path in skipped if path is not None]
    if unreadable:
        yield "\nCould not read UTF-8 source for these changed production files; review manually:"
        for path in unreadable:
            yield f"- {code_span(path)}"


def touched(base, head):
    # Stacked PRs can have more than one best common ancestor.
    return {key: delta for ancestor in git("merge-base", "--all", base, head).splitlines()
            for key, delta in changes(ancestor, head)}


def lean_hint(before, after):
    """Conservative textual hints only. No statement equivalence is inferred."""
    a, b = before.splitlines(), after.splitlines()
    if len(a) > len(b):
        seen = set()
        kept = []
        for line in a:
            if re.fullmatch(r"(?:(?:public|meta) )?import (?:all )?[\w.']+", line):
                if line in seen:
                    continue
                seen.add(line)
            kept.append(line)
        if kept == b:
            return "Repeated imports only · check build and visibility"

    # Require the entire edit to lie inside one indented theorem/lemma body.
    first = next((i for i, pair in enumerate(zip(a, b)) if pair[0] != pair[1]),
                 min(len(a), len(b)))
    last_a, last_b = len(a), len(b)
    while min(last_a, last_b) > first and a[last_a - 1] == b[last_b - 1]:
        last_a -= 1
        last_b -= 1
    start = next((i for i in range(first - 1, -1, -1) if a[i] and not a[i][0].isspace()), None)
    if start is not None and re.match(r"(?:(?:private|public|protected) )*(?:theorem|lemma) ", a[start]):
        body = a[first:last_a] + b[first:last_b]
        if (any(line.rstrip().endswith(":= by") for line in a[start:first])
                and body and all(not line or (line.startswith(" ") and not DECL.match(line))
                                 for line in body)):
            return f"Possible proof edit at L{first + 1} · independent delta review"
    return "Recheck statement, definitions and source"


def review_hint(key, delta):
    path, ref = key
    if ref:
        old, new = (row["status"] if row else "missing" for row in delta)
        scope = f"{old} → {new}" if old != new else f"{old}, row edited"
        return f"Ledger {scope} · verify scope and evidence"
    old, new, mode, new_mode = delta
    if mode != new_mode or mode != "100644":
        return "Added, removed or mode changed · full scope check"
    if path in {"HigherToposTheory.lean", "tests/ExamplePublicAPI.lean"}:
        return "Shared file · verify imports and retained API tests"
    if path.endswith(".lean"):
        return lean_hint(*(git("cat-file", "blob", oid, raw=True) for oid in (old, new)))
    return "Check file and affected dependencies"


def review_deltas(base, candidate, log, snapshots, reviewed, *, scoped=False):
    """Compare final content, including conflict resolutions and full reversions."""
    yield "\n## Integration review deltas"
    yield ("\nComparison points only. Confirm review links and both verdicts on the exact "
           "revision. Hints never grant approval. Unchanged files can depend on changed imports.")
    if scoped:
        yield "\nScoped replay only. Other PRs and unattributed changes are outside this review comparison."
    else:
        yield ("\nUnless supplied below, comparison points are the exact open heads listed "
               "at the end. Their review status is unverified.")
    matched = defaultdict(list)
    rows = defaultdict(list)
    remaining = {} if scoped else touched(base, candidate)
    for number, head in sorted(snapshots.items()):
        if number in reviewed:
            yield f"- #{number} · {head} (supplied review SHA)"
        if head not in log:
            yield f"  - **Hold #{number}.** This revision is absent from the new batch history."
            continue
        scope = touched(base, head)
        for key in scope:
            remaining.pop(key, None)
        for key, delta in changes(head, candidate):
            if key in scope:
                rows[key, review_hint(key, delta)].append(number)
                del scope[key]
        for key in scope:
            matched[key].append(number)
    for key, delta in remaining.items():
        status = ""
        if key[1]:
            status = " · final " + (delta[1]["status"] if delta[1] else "missing")
        rows[key, "No matching comparison point · trace origin and review" + status] = []

    # Keep differences on stacked heads visible without burying unique edits.
    primary, overlaps = [], []
    for (key, hint), numbers in sorted(rows.items()):
        path, ref = key
        item = path if not ref else f"{path} · {ref}"
        other = matched[key]
        target = overlaps if other and reviewed.keys().isdisjoint(numbers) else primary
        target.append(f"| {code_span(item)} | {pr_list(numbers)} | {pr_list(other)} | {code_span(hint)} |")
    yield f"\nReview prompts · {len(primary)} primary · {len(overlaps)} overlapping"
    yield from review_table(primary)
    if overlaps:
        yield "\n<details><summary>Overlapping changes · confirm which revision was reviewed</summary>"
        yield from review_table(overlaps)
        yield "\n</details>"


def pr_list(numbers):
    return ", ".join(f"#{n}" for n in numbers) or "—"


def review_table(rows):
    if rows:
        yield "\n| File or row | Differs from | Matches | Review prompt |"
        yield "|---|---|---|---|"
        yield from rows


def code_span(value):
    return "`" + re.sub(r"[`|\r\n]", "?", value) + "`"


def review_points(values):
    points = {}
    for value in values:
        if not re.fullmatch(r"[1-9][0-9]*=[0-9a-f]{40}", value):
            raise SystemExit("Supply --reviewed PR=FULL_COMMIT_SHA.")
        number, sha = value.split("=")
        if int(number) in points or commit(sha) != sha:
            raise SystemExit(f"Duplicate PR or invalid review commit for #{number}.")
        points[int(number)] = sha
    return points


def preview(base, candidate, pulls, reviewed=None):
    log = git("rev-list", "--topo-order", "--reverse", candidate, "^" + base).splitlines()
    order = stack_order(log, pulls)
    yield "# Proposed HTT integration · preflight only"
    yield f"\nBook main **{base}** · candidate **{candidate}**"
    if git("merge-base", base, candidate) != base:
        yield "\n**Hold.** Reconcile with main, regenerate the root and repeat verification."
    yield "\nOpen heads in ancestry order (parents first, draft marked D)"
    draft = {p["number"] for p in pulls if p["isDraft"]}
    yield "\n" + (", ".join(f"#{n}" + (" (D)" if n in draft else "") for n in order)
                  or "No matching open heads.")
    yield "\nPlease coordinate changes against these SHAs. A base or head move needs a new notice."
    points = {p["number"]: p["headRefOid"] for p in pulls if p["number"] in order}
    reviewed = reviewed or {}
    for p in pulls:
        if p["number"] in reviewed and reviewed[p["number"]] != p["headRefOid"]:
            yield (f"\n**Hold #{p['number']}.** Current head {p['headRefOid']} differs "
                   "from the supplied review SHA. Reconcile the handoff.")
    yield from private_import_warnings(base, candidate)
    yield from review_deltas(base, candidate, set(log), points | reviewed, reviewed)
    yield "\n## Possible public name overlaps"
    groups = {True: [], False: []}
    outside = [p for p in pulls if not p["isDraft"] and p["number"] not in order]
    edited = set()
    batch = additions(base, candidate, edited)
    inspect = [("Candidate", path) for path in sorted(edited)]
    hits = 0
    for p in outside:
        edited = set()
        other = additions(base, p["headRefOid"], edited)
        inspect.extend((f"#{p['number']}", path) for path in sorted(edited))
        for name, left, right in compare(batch, other):
            ns1 = outer_namespace(candidate, left)
            ns2 = outer_namespace(p["headRefOid"], right)
            groups[ns1 == ns2 or not ns1 or not ns2].append(
                f"| #{p['number']} | `{name}` | `{left}` | `{right}` |")
            hits += 1
    yield f"\nScanned {len(outside)} outside non-drafts. Found {hits} cross-file name pairs relative to main."
    for priority, rows in groups.items():
        heading = "Same or unknown first namespace" if priority else "Different first namespaces"
        yield f"\n### {heading} · {len(rows)}\n"
        yield "| Open non-draft | Name | Candidate file | Other file |"
        yield "|---|---|---|---|"
        yield from rows
    if inspect:
        yield "\n### Check full names after namespace edits\n"
        yield "A scope change can rename declarations without changing their headers.\n"
        for side, path in inspect:
            yield f"- {side} · {code_span(path)}"
    yield ("\nCheck namespaces, comments, private sections, signatures and dependencies by hand. "
           "The scan can miss split headers, same-file edits, generated names and rebased stacks. "
           "Review each included head, any handoff constraints, remaining drafts, "
           "the combined diff and all gates before integration.")
    yield "\n## Exact open heads in the candidate"
    for p in sorted(pulls, key=lambda row: row["number"]):
        if p["number"] in order:
            yield f"- #{p['number']} · " + p["headRefOid"]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("candidate")
    parser.add_argument("--reviewed", action="append", default=[], metavar="PR=SHA",
                        help="Compare a full SHA from the review record (repeatable).")
    parser.add_argument("--replay-base", metavar="BASE",
                        help="Offline, scoped replay of --reviewed revisions against this base.")
    args = parser.parse_args()
    if git("rev-parse", "--is-shallow-repository") != "false":
        raise SystemExit("Fetch full history first.")
    reviewed = review_points(args.reviewed)
    candidate = commit(args.candidate)
    if args.replay_base:
        if not reviewed:
            parser.error("--replay-base requires at least one --reviewed PR=SHA")
        base = commit(args.replay_base)
        if git("merge-base", base, candidate) != base:
            parser.error("Replay base must be an ancestor of the candidate.")
        log = set(git("rev-list", candidate, "^" + base).splitlines())
        report = list(private_import_warnings(base, candidate))
        report.extend(review_deltas(base, candidate, log, reviewed, reviewed, scoped=True))
        print(f"# Scoped replay · base {base} · candidate {candidate}", *report, sep="\n")
        return
    base = commit("origin/main")
    pulls = json.loads(subprocess.check_output([
        "gh", "pr", "list", "--repo", REPO, "--limit", "1000",
        "--json", "number,isDraft,headRefOid"]))
    if len(pulls) >= 1000 or len({p["number"] for p in pulls}) != len(pulls):
        raise SystemExit("Queue truncated or changed during pagination.")
    heads = [p["headRefOid"] for p in pulls]
    kinds = git("cat-file", "--batch-check=%(objecttype)", lines="\n".join(heads)).splitlines()
    if kinds != ["commit"] * len(heads):
        raise SystemExit("Missing PR commits. Refresh pull refs and retry.")
    report = list(preview(base, candidate, pulls, reviewed))
    fresh = json.loads(subprocess.check_output([
        "gh", "pr", "list", "--repo", REPO, "--limit", "1000",
        "--json", "number,isDraft,headRefOid"]))
    if sorted(pulls, key=lambda p: p["number"]) != sorted(fresh, key=lambda p: p["number"]):
        raise SystemExit("Queue changed during scan. Update local refs and retry.")
    if git("ls-remote", "origin", "refs/heads/main").split()[0] != base:
        raise SystemExit("Remote main moved. Fetch, rebuild the candidate and rerun.")
    print(*report, sep="\n")


if __name__ == "__main__":
    if not sys.stdout.isatty():
        sys.stdout.reconfigure(encoding="utf-8")
    main()
