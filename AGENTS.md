# HTT Book agent instructions

Before planning or claiming, check [scope exceptions](docs/scope-decisions.csv) and live Hub decisions.
Leave ordinary items unmarked. Record only maintainer decisions, one row per
edition, `ref` from `docs/ledger.csv` and affected clause (`aspect`).
Use `deferred` for postponement, `external` for an outside premise or
`excluded` for omission. Give the reason and link the Hub decision.
Update or remove a row when superseded. Preserve proof status and unaffected clauses.
Follow the Hub [Book stack handoff](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/blob/main/okf/automation/workflows/staging.md#book-stack-handoff) for dependent drafts.

When adding, renaming or deleting modules, follow the [generated root workflow](README.md#generated-book-root).
Workers build with a locally generated root and leave it out of their commits.
Only serial integration commits the regenerated root before landing on main.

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
Check the [ledger status rules](README.md) and notes before selecting work.
Exclude `refuted` items from ordinary proof searches. Preserve this status when
adding a corrected theorem or proving other clauses. Document the failed clause
and counterexample in the notes, including the scope of any Lean verification.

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

Keep an existing warm build. For a fresh Book checkout, follow the
[cache instructions](README.md#download-the-book-cache) before starting Lean.
Run `lake exe cache get` for Mathlib and `python tools/get-cache.py` for HTT.
The latter replaces `.lake/build`. Never restore into an active worktree
while another process is using its build outputs. Start with the affected
targets. If Lake unexpectedly starts a broad rebuild, stop and report the
first invalidation, checkout SHA and cache SHA on the work unit. Check
[Hub #4117](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4117)
before requesting another shared build. Report only checks run on your revision.

For dependency changes, test the actual imports in a clean checkout with pinned
revisions and a committed Lake manifest. For API migrations, check
representative callers through `import HigherToposTheory` before and after the
change. Run the [Book checks](README.md#build). The default build includes the
tests and the axiom audit.

In the PR, distinguish direct imports, proved comparisons, adapted code and
mathematical references. Count a ledger item only when the full statement
checks in the Book. Link shared blockers and completed migrations
back to the tracker.

## Write tests

Put mathematical witnesses, non-examples and counterexamples in
`Examples/<Name>.lean`. Import the individual modules needed by the proof.
Keep public name checks and import regressions in `tests/`. Both directories
are part of the default build. Do not import them into the Book.

For new Book root checks, mirror the module path under `tests/PublicAPI/`,
import only `HigherToposTheory` and leave `tests/ExamplePublicAPI.lean` unchanged.
Put each other test in `tests/<Name>.lean`. The default build picks it up as
`tests.<Name>`, and `lake --wfail build` checks it with warnings fatal. Test
what the library build does not already show: concrete instances showing that
hypotheses can be met, counterexamples, and what a `module` import exposes. Do
not restate a theorem's type as an `example` that only applies the theorem, and
do not add `#print axioms`, because `tests/AxiomAudit.lean` checks axioms
automatically. To check that a declaration stays available without using it,
resolve its name, as in `example : List Lean.Name := [``foo]`.
