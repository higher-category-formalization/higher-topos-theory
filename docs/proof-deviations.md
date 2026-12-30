# Proof deviations in Higher Topos Theory

[Register](proof-deviations.csv) · [Source ledger](ledger.csv) · [HTT findings](https://github.com/higher-category-formalization/.github/blob/main/profile/finding/htt.md)

Use the [register](proof-deviations.csv) to ask how a Lean proof differs from
the [April 9, 2017 edition](https://www.math.ias.edu/~lurie/papers/HTT.pdf).
Search by item number and read each row for that item. Page numbers refer to
the printed pages. Historical coverage is incomplete.

| Kind | What changed | What to check |
| --- | --- | --- |
| Erratum | The project adopted a corrected reading of a statement or construction. | Compare the original and corrected hypotheses, maps and conclusion. Follow the decision on the source report. |
| Alternative proof | Lean reaches the same conclusion by a different argument. | Check that the hypotheses agree and identify the step or dependency that changed. |
| Gap filled | Lean supplies an argument the text omits. | Identify the omitted step and check that the proof discharges it in the generality used. |

A different proof alone gives no reason to suspect a source error. An erratum
here records the project's reading. Author confirmation requires separate
evidence. The [Findings editorial guide](https://github.com/higher-category-formalization/.github/blob/main/profile/finding/README.md#reading-the-checks)
explains the evidence attached to source reports.

## Historical comparisons

The [provisional list](proof-deviations-provisional.md) keeps comparisons
awaiting review separate from the register. It includes the ledger evidence
for each candidate.

| Item | Difference | Evidence |
| --- | --- | --- |
| [Proposition 2.2.5.8, pp. 94–95](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=112) | To pass from categorical equivalence to weak categorical equivalence, Lean factors through an isofibration instead of invoking 1.2.7.3. | [Proof](../HigherToposTheory/Chapter4/CategoricalEquivalenceConverse.lean#L169-L216) · [Review](https://github.com/higher-category-formalization/higher-topos-theory/pull/328#pullrequestreview-6396058870) |
| [Lemma 7.3.3.5, p. 765](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=783) | The boundary inclusion can fail to be full. An explicit inverse proves the restriction equivalence without that premise. | [Source report #3732](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3732) · [Witness](../HigherToposTheory/Chapter7/ProductBoundaryErratum.lean#L1938-L1953) · [Inverse](../HigherToposTheory/Chapter7/ProductLeftExactInverse.lean#L843-L864) |

## Appendix A

### Proposition A.3.1.10

[Printed pp. 854–856](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=872) · [Source report #2938](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/2938)

| Aspect | Printed argument or statement | Lean formalization | Evidence |
| --- | --- | --- | --- |
| Tensor comparison | The displayed map goes from S ⊗ F(X) to F(S ⊗ X). | The enriched right adjoint gives the mate F(S ⊗ X) → S ⊗ F(X). The corrected hypothesis requires this mate to be a weak equivalence for cofibrant inputs. | [Variance decision](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/2938#issuecomment-8172117398) |
| Converse (2) ⇒ (1) | The proof on p. 855 factors the adjoint map and uses corepresentability. | Bifibrant representatives show that the right derived functor is fully faithful and essentially surjective. The Quillen equivalence criterion then applies. | [Lean proof](../HigherToposTheory/Chapter1/EnrichedQuillenEquivalence.lean#L512-L532) · [Proof decision](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3878#issuecomment-8173661260) |

The second row concerns the proof under the corrected hypothesis. Neither
row changes the status of Remark A.3.1.9. Consult the [ledger](ledger.csv)
for the status of each item.

## Adding an entry

1. Locate the numbered item and printed passage. For a suspected source
   error, check the [HTT findings](https://github.com/higher-category-formalization/.github/blob/main/profile/finding/htt.md)
   and link the relevant report. Distinguish a proposed correction from an
   adopted one.
2. In the [CSV](proof-deviations.csv), use one row per distinct aspect.
   Give the item number, printed pages, kind and a short aspect name.
   Summarize the printed step, the Lean argument and the reason for the
   difference. State any change in assumptions explicitly.
3. Link the evidence and the review or decision for that aspect. Describe
   what remains open if the review covers only one implication. When later
   proofs reuse the same argument, refer back to the original entry.
4. Check the [ledger](ledger.csv) separately. An entry here confers no
   proof credit. Follow the [review and integration process](../README.md#review-and-integration)
   for any change in coverage.
