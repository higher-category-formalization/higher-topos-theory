# HTT Book agent instructions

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
- If a shared result is missing, identify the smallest upstream change and
  link its work unit to the consumer. If reuse is blocked, record the concrete
  gap and what remains untested. A justified local proof can proceed while
  the gap is open. Preserve attribution and license notices for adaptations.

## Verify reuse

For dependency changes, test the actual imports in a clean checkout with
pinned revisions and a committed Lake manifest. For API migrations, check
representative callers through `import HigherToposTheory` before and after
the change. Run the [Book checks](README.md#build) and audit axioms.

In the PR, distinguish direct imports, proved comparisons, adapted code and
mathematical references. Count a ledger item only when the full statement
checks in the Book. Link shared blockers and completed migrations
back to the tracker.
