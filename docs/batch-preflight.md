# Before a Book batch lands

The serial integrator can publish a short notice on the existing Hub handoff
before the final build. Use the exact Book base, the frozen candidate and the
list of included PRs from this read-only helper. Mention any held descendants.
Update the same notice if either revision changes. Only the integrator should
announce a batch. This tool sends nothing.

```sh
git fetch origin main
git fetch --no-tags origin '+refs/pull/*/head:refs/hcf-preflight/*'
python3 tools/batch_preflight.py <candidate-commit> > /tmp/htt-batch.md
```

Use a full clone of the official Book with the candidate already fetched,
GitHub CLI access and a current origin/main. If an object is missing, verify
the PR head in GitHub and fetch it explicitly. The scan reads Git objects
without checking out, building or executing contributor code.

1. Review the proposed order. Exact open heads reachable from the candidate
   but absent on main appear in ancestry order. Compare with the handoffs.
   Check rebases, cherry-picks, closed parents and semantic dependencies by
   hand. Hold an included draft and its dependents until resolved.
2. Inspect newly added names from different files in the candidate and in
   outside non-draft PRs. Check actual namespaces and signatures, then agree
   on reuse or a rename with the owners. The scan subtracts matching written
   names per file before comparing short names, so a change from `Old.x` to
   `New.x` is visible. Inspect edits to `namespace` lines in existing files
   even when no pairs appear. An unchanged header can acquire a new full
   name. This text scan cannot resolve scopes. Short names produce false
   positives. Rehearse same-file edits and run the combined build.
3. Recheck main and every intended head before posting or landing. Keep the
   serial lease, independent reviews, generated root, full build, axiom
   audit and Hub checks. A queue entry alone never authorizes a merge.

Suggested notice

> Preparing Book batch on MAIN_SHA with candidate CANDIDATE_SHA.
> Parents first — PR_LIST. Held — HOLDS. Please use these revisions for
> compatibility checks. I will update this handoff if they change.

## Review the integrated revision

The live scan also compares each included open head with the final candidate.
An open head is a comparison point. Its presence says nothing about a review.
When reading the PR and Hub reports, pass each exact reviewed commit with
`--reviewed PR=FULL_SHA` (repeatable). Verify that the SHA belongs to the
cited PR and that the reviewer covered the intended scope. The helper does
not interpret comments, labels or approvals.

A moved open head or a supplied SHA absent from the new batch history gets a
**Hold**. Reconcile it with the handoff before counting that PR. A rebased
or cherry-picked change needs separate evidence on the revision in use.

For an offline check of an already mounted result, give the pre-batch base,
the mounted commit and one or more review SHAs. Review-delta comparisons are
limited to the supplied review scope, without consulting the live queue. The
separate private-import report still compares the whole production delta from
the exact base to the exact candidate; it grants no review coverage to paths
outside the supplied scope. For example, replay
[Book #1701](https://github.com/higher-category-formalization/higher-topos-theory/pull/1701#issuecomment-7995594435)
in [Batch 11](https://github.com/higher-category-formalization/higher-topos-theory/pull/1877).

```sh
python3 tools/batch_preflight.py 937790821e8f0b22ef070743f3eaa8abfab7d1d9 \
  --replay-base d785e711c84a8f7cd1aa1673666729a0dd96da7d \
  --reviewed 1701=a721558f610db9532bfe0ea9d3e31293f2356dfa
```

The report points to the [two-line proof adjustment](https://github.com/higher-category-formalization/higher-topos-theory/commit/cafabeeffff794cc3003fbe3ee5716bcb04ce04b)
and two shared files. See the [maintainer discussion](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3710#issuecomment-8026727897)
about the required independent decision.

### Review newly added private-scope imports

The report also compares the literal private-scope `import all` targets in
each changed regular production Lean file, including `HigherToposTheory.lean`
and files under `HigherToposTheory/` (not Examples or tests). It reads the full
old and new source headers from their Git blobs, skips line and nested block
comments, accepts `!` and `?` in identifier components, and gives the
first candidate import-keyword line for each newly added target. An unchanged,
reordered or removed edge is not a new edge; a move between files is new at
its destination. An ordinary import changed to
`import all` is new. Optional `public` and `meta` modifiers are recognized for
triage, not syntax validation.

This is a lightweight report-only visibility prompt, not the Lean parser or
a transitive dependency analysis. An intended private import is still a
warning; check the affected clients and justify it. A warning is not a defect
or automatic hold. In particular, absence of one previously troublesome
target is not absence of all warnings, nor evidence of a native build pass.
If the production file delta cannot be listed or a source blob cannot be read,
the warning section explicitly requests manual review. This does not suppress
existing review comparison or ledger validation failures.

For the actual [#6628 diagnostic](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/6628),
against Book base `172a554246dd070391bc174e362a0cbb718f63b1`, both failed
seven-input candidates (`fb1e01a6154b696174ab1ba3370c3b11141568cc` and
`cd107bc2ab193026d84715e40582f8c702530f61`) have two file-local edges:
`Chapter5/FactorizationSystems.lean` to `HigherToposTheory.Chapter6.ArrowPullbacks`
(L17, the diagnosed failure edge) and `Chapter3/EnrichedModel/CardinalSurjectivity.lean`
to `HigherToposTheory.Chapter1.CardinalAccessibleSurjectivity` (L3, the intended
[#2650](https://github.com/higher-category-formalization/higher-topos-theory/pull/2650) edge).
The frozen six-input candidate `20f06fa0579a85d29a587f29cf0657f6b0502e10`
still has the latter edge, but not the former. The actual reworked
[#2697](https://github.com/higher-category-formalization/higher-topos-theory/pull/2697)
scope at `5ee2682d9ba87124c738138f14a5e5737b0778a7` adds no private import in
FactorizationSystems against the same preimage. That is a file-scope
diagnosis, not a statement about every path on the historical branch.
Keep all formal/native and integration gates unchanged.

### Read the table

Each comparison covers paths changed from any best common ancestor with
the base, including inherited stack changes. The scan checks final file
content and mode, so a merge resolution or a full reversion is visible.
The ledger is compared by HTT reference and all CSV fields. Reordering and
quoting alone do not change a claim. Renames appear as removal and addition.

* **Differs from** lists comparison points with a different final file or row.
  **Matches** lists other points that touched it and agree with the candidate.
  Expand overlaps to check the later change. Differences from explicitly
  supplied review SHAs always stay in the main table.
* **No matching comparison point** means a final batch change falls outside
  those scopes. Trace it to a handoff or integration edit. A missing match
  alone does not establish a missing review.
* Read the actual patch with
  `git diff --no-ext-diff --no-textconv REVIEW_SHA CANDIDATE_SHA -- PATH`.
  The hints use text and indentation. They cannot establish unchanged Lean
  types, resolve notation or track transitive dependencies.

### Record the decision

Apply the existing [Hub review rules](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/blob/main/okf/automation/workflows/adversarial-review.md).
A clean report grants no clearance. Keep all required checks on the final
revision. If the scope is unclear, request full independent review.

| Change | Evidence to collect |
|---|---|
| Repeated imports or shared files | Inspect the diff, regenerated root, visibility and retained API tests. Record the build and axiom audit. |
| Possible proof edit | Ask an independent reviewer to verify the changed proof on the final revision and confirm the statement, assumptions and affected definitions still agree. |
| Changed statement, definitions, dependencies or uncertain scope | Reconstruct the claim from the source and recheck the affected consumers. |
| Changed ledger status, declarations or notes | Identify the clause and supporting declaration, justify any promotion or demotion and link the decision. |

For the existing handoff, record the PR and original review link, reviewed
SHA, candidate or mounted SHA, changed paths and HTT rows, reviewer identity,
local correctness, source applicability, remaining conditions and links to
the checks and explicit verdict. Recheck if the target revision changes.
