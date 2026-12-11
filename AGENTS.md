# HTT Book agent instructions

## One-time report on reuse of `lean-formalizations`

Before starting the next HTT Book work unit, the lead implementation agent
(Codex or another automated agent) must check the discussion on
[Hub issue #580](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/580).
This report is due **once for the entire repository**. Reviewers and subagents
leave it to the lead.

If the issue is closed or a comment already reports the Book's reuse status,
skip this step. Otherwise, recheck the latest comments immediately before
posting and add one short comment on **Hub #580** headed **HTT Book reuse status**.
Answer the [original questions](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/581#issuecomment-7618772870)
using existing evidence.

- Which results did the Book import directly, adapt, or use as mathematical
  references? Cite the relevant declarations or PRs, such as
  [Book #54](https://github.com/higher-category-formalization/higher-topos-theory/pull/54) and
  [Book #55](https://github.com/higher-category-formalization/higher-topos-theory/pull/55).
- Has anyone tested the foundation modules against the Book's Lean and Mathlib
  pins? Give the first observed failure, if any. Distinguish untested cases
  from known incompatibilities.
- Would the join constructions need a comparison theorem even with aligned
  versions? Which upstream change would help most?

No extra build or pin change is required. Leave the tracker open.
If you cannot read the discussion or post the report, mention that in the
work-unit handoff so the next lead can retry.
