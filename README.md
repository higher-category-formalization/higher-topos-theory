# Higher Topos Theory in Lean

This project will formalize the mathematical results in Chapters 1–7 and the
supporting Appendix A of Jacob Lurie's *Higher Topos Theory*, in source order.
The canonical source is the [April 9, 2017 PDF](https://www.math.ias.edu/~lurie/papers/HTT.pdf)
identified as the latest edition on the [author's IAS homepage](https://www.math.ias.edu/~lurie/).

The [source ledger](docs/ledger.csv) lists 1,730 numbered items in order, with
the subsection, PDF page, and printed page. PDF pages are one-based. `planned`
includes partial work. `blocked` records a specific unresolved prerequisite.
Only `reused` and `proved` count toward Lean coverage of the full printed item.
`refuted` records a counterexample to at least one printed assertion. Identify
the failed clause and give the example or a reference in `notes`. Distinguish
informal evidence from checked Lean declarations and retain corrected results.
A typo, a proof gap or a suspected error alone does not qualify.

Record the Lean declaration and
any difference in assumptions, and add unnumbered mathematical results when
reviewing their subsections. The repository uses original notes and Lean
code with references by number and page. Keep copies of the book, its prose,
and screenshots out of the repository.

## Findings and proof deviations

The [HTT findings guide](https://github.com/higher-category-formalization/.github/blob/main/profile/finding/htt.md)
tracks reports about the source text. The [proof deviations guide](docs/proof-deviations.md)
explains how the Lean development handles corrections, alternative proofs and
steps left to the reader. Browse the [register](docs/proof-deviations.csv) by
item number or see the [provisional comparisons](docs/proof-deviations-provisional.md)
awaiting review. The [source ledger](docs/ledger.csv) records proof status.

## Review and integration

For a stacked PR, list its parents and the exact Book base. Record the
[review](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/blob/main/okf/automation/workflows/adversarial-review.md)
on the Hub work unit with the full head SHA. Describe the review context,
local correctness and source applicability separately. A fresh-context
subagent in the same thread can give an independent judgment. A separate
account, device or model is optional. Recheck changes after a push and
respect required GitHub approvals.

Before restacking, check the current
[Staging handoff](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/blob/main/okf/automation/workflows/staging.md).
Use the [batch preflight](docs/batch-preflight.md) to prepare the integration
notice, the [ledger report](docs/ledger-handoffs.md) to find partial or stale
entries, and the [maintenance report](docs/maintenance.md) to investigate
import candidates. These reports are advisory. Confirm findings before
changing credit, removing imports or clearing a batch.

## Generated Book root

For module changes use Python 3.10+ in a clean worktree. Run these commands
before committing, then stage only the worker files. The first command
overwrites `HigherToposTheory.lean`. Save any manual edits elsewhere first.

```sh
python3 tools/generate_root.py --write
lake --wfail build
lake env lean tests/AxiomAudit.lean
```

Leave the generated root out of worker commits. Every new Lean file below
`HigherToposTheory/` becomes a public import in path order. Keep private
helpers in the owning module. Use identifier components such as `Chapter5/Foo`.
`tools/root_legacy.txt` freezes the direct imports in their original order
above the separator and the indirect modules below it at 93779082. Leave
this snapshot unchanged. Reusing a legacy path retains its original policy.
When moving an indirect module or changing its imports, check visibility
and the audit explicitly.

**Serial integration.** Combine worker changes on `agent/integrator/...`,
run the three commands above on the combined tree, and commit the generated
root with the batch. Run `python3 tools/generate_root.py --check` on the
committed candidate before merging. Never merge a worker head with a stale
root directly into main. For older PRs that appended imports, keep the base
root during conflict resolution and regenerate after applying the sources.
Review any custom root directives separately before regenerating.

The Book root workflow generates in a disposable PR checkout. It requires
an up-to-date committed root on integration PRs, merge groups and main.
These Python checks leave the Lean build and explicit audit to the worker
and integrator.

## Build

### Download the Book cache

On a fresh checkout, run these commands from the Book repository root.
Use Git, the pinned Lean toolchain and Python 3.10 or newer. For Python
3.10–3.13, install `zstandard` with `python -m pip install zstandard` in
your Python environment. Python 3.14 includes Zstandard support.

```sh
lake exe cache get
python tools/get-cache.py
```

The first command fetches Mathlib dependencies. The second downloads the
Book's compiled files without credentials. It tries your exact Git HEAD
first. If that manifest is missing, it tries the latest published cache for
your Lean toolchain. A **warm start** means the revisions differ. Let Lake
check the modules you need, for example `lake --wfail build Examples.ArrowBifibrations`.
Run the full checks below when required. A cache hit alone verifies no changes.

Stop Lean and Lake before restoring. The script checks the archive size and
SHA-256, then replaces `.lake/build` and keeps the previous directory as
`.lake/build.backup-<timestamp>`. Allow space for the download, unpacked files
and any backup. Keep an already warm build unless you need to replace it.
The archives are unsigned. Only use a source you trust.

Before transferring the archive, the client checks free space on the filesystem
holding `.lake`. It budgets the download plus 64 MiB, and for restores also
the expanded size plus 4 KiB per file. This is an estimate. It never deletes
the existing build to free space.

Only one restore can run per checkout. The lock does not stop Lean or Lake.
After an interruption, inspect `.lake/htt-restore.lock` for the process ID and
backup path. Confirm the restore has exited and stop Lean and Lake. If
`.lake/build` is missing and the recorded backup exists, rename the backup
to `.lake/build`. If both exist, keep both until you verify the build.
Remove the stale lock only after these checks. If neither exists, retry the
restore after clearing the stale lock.

- `--latest` selects the latest cache for the pinned toolchain.
- `--commit <full-sha>` requires that Book revision with no fallback.
- `--download-only` saves the verified archive under `.lake/` without restoring.

See [Hub #4117](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4117)
for build status and requests. If no cache is available, you can still build
from source.

### Build and verify

The project fixes Lean 4.36.0 and Mathlib's
[`v4.36.0` revision](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842)
(Apache-2.0) in the Lake configuration and manifest. This pair supplies the
simplicial-set import in the root module and can reuse the existing cloud
cache. With the fixed toolchain available, run:

```sh
lake --wfail build
```

The default build checks the Book, `HigherToposTheoryExamples` and
`HigherToposTheoryTests`. The witnesses and counterexamples in `Examples/`
import individual modules so unrelated changes to the Book root do not
invalidate their Lake cache. Run `lake --wfail build Examples.ArrowBifibrations`
to check one example. The Book never imports examples or tests.

Add root export checks to `tests/PublicAPI/<Chapter>/<Module>.lean`, mirroring
the source path below `HigherToposTheory/`. Import only `HigherToposTheory`
so a missing export fails the test. Leave `tests/ExamplePublicAPI.lean` for
legacy checks. The existing `tests.+` glob includes nested files. For example,
run `lake --wfail build tests.PublicAPI.Chapter5.DiagramSliceAdjunction`.

Use
`tests/Chapter<N>Imports.lean` for names exported by a group of chapter modules.
A grouped check only verifies availability across the combined imports. Keep
a separate narrow test when a particular import must suffice for elaboration,
instance search or definitional equality. This also keeps unrelated changes
out of the dependencies of those tests and the mathematical examples.

`tests/AxiomAudit.lean` fails the build if any Book declaration depends on an
axiom other than `propext`, `Classical.choice` and `Quot.sound`, or if the root
module does not import some module under `HigherToposTheory/`. Lake does not
rerun the audit when a new source file appears that no module imports, so after
adding a module also run `lake env lean tests/AxiomAudit.lean`. Tests therefore
need no `#print axioms`. A single test can still be checked with `lake env lean
-DwarningAsError=true tests/<Name>.lean`.

Lake builds modules in parallel, and some tests load the whole Book. On a
machine with little memory, limit Lean's worker pool, for example
`LEAN_NUM_THREADS=4 lake --wfail build`. Out-of-memory failures show up as
`failed to read file ... .olean` or `std::bad_alloc`.

Run the Python checks only when their inputs change. Run the source ledger check
below when `docs/ledger.csv` changes, and `python3 -m unittest
tests.test_source_index tests.test_ledger_drift` when `tools/` changes.

Run `python3 tools/check_ledger_drift.py` when `docs/ledger.csv` or a headline
docstring such as `/-- **HTT Lemma 1.2.3.4.**` changes. It fails when a headlined
item is not `proved` in the ledger: update the row, or record the reason in
`tools/ledger_drift_allowlist.csv`.

To reproduce the source ledger check, use Python 3 and
Poppler's `pdftotext`. The check validates the source checksum and reads its PDF
from standard input.

```sh
set -o pipefail
curl -fsSL https://www.math.ias.edu/~lurie/papers/HTT.pdf | python3 tools/check_source_index.py -
```
