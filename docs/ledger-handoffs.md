# Reading the Book between integrations

Run this from the Book root to see chapter totals, time-sensitive wording and
a linked excerpt for every planned item listing declarations.

```sh
python3 -m tools.ledger_handoffs
python3 -m tools.ledger_handoffs --ref origin/main --compare HEAD --live
```

The first command is offline. The second compares committed notes by HTT
reference and uses an authenticated GitHub CLI to check explicit Book PRs
in the same sentence. Fetch both revisions first. Output goes to stdout.
An unavailable lookup affects only that PR. Check its state separately.
The report stops before computing coverage if the ledger schema, references
or declaration lists for covered entries are invalid. A nonempty name is
only a ledger record. Check the corresponding Lean declaration separately.

For a candidate update, check the referenced PR's merge SHA against the
chosen revision and read the actual declaration, universe bounds and remaining
hypotheses. The scanner matches a small English vocabulary. It can miss
implicit references or quote a historical statement. A different note on a
staged branch leaves main unchanged. Coordinate with the author of any
pending ledger edit.

Only proved and reused rows count as complete. A planned row may already
name a definition, one direction, a conditional result or a test. A row
without names may have work on other branches. The excerpts locate evidence
for further review without estimating a fractional proof.
