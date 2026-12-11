# HTT Book agent instructions

## Choose work that advances the whole project

Consider how each Book contribution affects the cost of later proofs here
and in other books. Give shared definitions, compatibility fixes and the
consolidation of duplicate proofs the same consideration as new book results.
When the same obstacle repeatedly prevents reuse, prioritize removing its
cause before starting another local port. While someone else works on the
fix, choose independent work that will still be useful once it lands.

At each milestone, review what later proofs can now reuse and where local
ports are accumulating. Treat ledger and PR counts as partial measures of
progress.

## Plan from the book and the shared libraries

For each definition, construction or theorem, identify the source statement,
its hypotheses, universe bounds and the later results that need it. Check
Mathlib, [lean-formalizations](https://github.com/higher-category-formalization/lean-formalizations),
the [Hub inventory](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/blob/main/okf/generated/inventory.json)
and related issues and PRs. Read the actual declarations at the revisions
available to the Book. Check what is already in progress before starting a
second implementation.

When choosing work, prioritize shared prerequisites that unblock later results.
Check [the reuse tracker](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/580)
for ready integration work before starting another local port.
Keep deferred examples and other items visible in the [ledger](docs/ledger.csv).
Follow the [Hub workflow](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/blob/main/okf/automation/parallel-workflow.md)
for claims, independent review and integration.

## Share implementations and preserve the Book API

- Import the narrowest suitable module when the statements agree. Keep
  reusable mathematics in the foundational library and book-specific
  statements, source references and specializations here. Dependencies run
  from the Book to the library only.
- When the same construction already exists in both places, converge on one
  shared implementation behind the existing Book names, signatures and root
  imports. Use a thin wrapper when possible. If presentations differ, prove
  the comparison and the equations used by downstream proofs before switching
  those proofs over. Preserve genuinely different models and hypotheses.
- If reuse is blocked, record the evidence and what remains untested. Identify
  the smallest upstream change and the Book results it would unlock. Link
  the existing Hub work unit or propose one for the owning lane with a
  concrete check that would demonstrate reuse.
- A local implementation is appropriate if it has independent mathematical
  value or if waiting would materially delay other work. Explain the trade-off
  in the PR and how to consolidate the implementations later where applicable.
  Preserve attribution and license notices for adaptations.

## Verify reuse

For dependency changes, test the actual imports in a clean checkout with
pinned revisions and a committed Lake manifest. For API migrations, check
representative callers through `import HigherToposTheory` before and after
the change. Run the [Book checks](README.md#build) and audit axioms.

In the PR, distinguish direct imports, proved comparisons, adapted code and
mathematical references. Count a ledger item only when the full statement
checks in the Book. Link shared blockers and completed migrations
back to the tracker.
