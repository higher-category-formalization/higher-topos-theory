module

public import HigherToposTheory.Chapter5.PrRKappaLimitSectionModel
public import HigherToposTheory.Chapter5.SubcategoryLimitClosureComplete

/-!
# HTT Proposition 5.5.7.6 from HTT Propositions 5.5.3.3(1) and 5.5.3.17

[HTT §5.5.7](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=521) (April 9, 2017, printed
p. 503). Proposition 5.5.7.6 says that for a regular cardinal `κ` the ∞-category `Pr^R_κ` admits
small limits and that the inclusion `Pr^R_κ ⊆ \widehat{Cat}_∞` preserves small limits.

`largePrRKappa_hasSmallLimits_and_preserves_of_closure` proves it from two closure-form inputs:
Theorem 5.5.3.18 (`IsClosedUnderSmallLimitDiagrams prR`) and Remark 5.4.7.13 for `κ`-filtered
colimits (`IsClosedUnderSmallLimitDiagrams (largeCatKappaFiltered κ)`). This file discharges both
as far as they are proved:

* Remark 5.4.7.13 is proved for every regular `κ`:
  `SubcategoryLimitClosureComplete.largeCatKappaFiltered_isClosedUnderSmallLimitDiagrams`.
* Theorem 5.5.3.18 in closure form is `prR_isClosedUnderSmallLimitDiagrams`, which is proved
  from HTT Proposition 5.5.3.3(1) (`PresentableFibrationClassification`) and HTT
  Proposition 5.5.3.17 (`SectionPresentability`). These two remain explicit hypotheses.
  Proposition 5.5.3.3(1) is formalized for bases in `SSet.{u + 1}`, given Corollary 5.5.2.9(2)
  (`ClassifiesCartesianFibration.isPresentableFibration_iff_of_adjointFunctorTheorem`), while
  `PresentableFibrationClassification` quantifies over bases in the universe `SSet.{u + 2}` of
  `\widehat{Cat}_∞`. Proposition 5.5.3.17 is proved only in part.

## Main declarations

* `largePrRKappa_hasSmallLimits_and_preserves_of_prR`: HTT Proposition 5.5.7.6 from Theorem
  5.5.3.18 in closure form alone.
* `largePrRKappa_hasSmallLimits_and_preserves_of_presentableFibrations`: **HTT Proposition
  5.5.7.6** from HTT Propositions 5.5.3.3(1) and 5.5.3.17.
-/

public section

open CategoryTheory Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-- **HTT Proposition 5.5.7.6, from Theorem 5.5.3.18 in closure form.** Let `κ` be a regular
cardinal. If `Pr^R` is closed under small limit diagrams in `\widehat{Cat}_∞`, then `Pr^R_κ`
admits small limits and the inclusion `Pr^R_κ ⊆ \widehat{Cat}_∞` preserves small limits.
Remark 5.4.7.13 for `κ`-filtered colimits is
`SubcategoryLimitClosureComplete.largeCatKappaFiltered_isClosedUnderSmallLimitDiagrams`. -/
theorem largePrRKappa_hasSmallLimits_and_preserves_of_prR
    {κ : Cardinal.{u}} (hκ : κ.IsRegular)
    (hPrR : IsClosedUnderSmallLimitDiagrams prR.{u}) :
    (∀ {K : SSet.{u + 2}} [FunctorToTypes.Small.{u} K]
      (p : K ⟶ (largePrRKappa.{u} κ : SSet.{u + 2})),
      ∃ c : simplicialJoin (Δ[0] : SSet.{u + 2}) K ⟶ (largePrRKappa.{u} κ : SSet.{u + 2}),
        simplicialJoinInr _ K ≫ c = p ∧ IsLimitDiagram c) ∧
      PreservesSmallLimitDiagrams.{u} (largePrRKappa.{u} κ).ι :=
  largePrRKappa_hasSmallLimits_and_preserves_of_closure hκ hPrR
    (SubcategoryLimitClosureComplete.largeCatKappaFiltered_isClosedUnderSmallLimitDiagrams hκ)

/-- **HTT Proposition 5.5.7.6, from HTT Propositions 5.5.3.3(1) and 5.5.3.17.** Let `κ` be a
regular cardinal. The ∞-category `Pr^R_κ` admits small limits: every small diagram in `Pr^R_κ`
extends to a limit diagram in `Pr^R_κ`. The inclusion `Pr^R_κ ⊆ \widehat{Cat}_∞` preserves small
limits: it carries every small limit diagram of `Pr^R_κ` to a limit diagram of
`\widehat{Cat}_∞`.

The hypotheses are the two results that the proof of Theorem 5.5.3.18 cites and that are not
proved in the universe of `\widehat{Cat}_∞`: HTT Proposition 5.5.3.3(1)
(`PresentableFibrationClassification`) and HTT Proposition 5.5.3.17 (`SectionPresentability`).
Theorem 5.5.3.18 in closure form is `prR_isClosedUnderSmallLimitDiagrams`. -/
theorem largePrRKappa_hasSmallLimits_and_preserves_of_presentableFibrations
    {κ : Cardinal.{u}} (hκ : κ.IsRegular)
    (h3 : PresentableFibrationClassification.{u}) (h17 : SectionPresentability.{u}) :
    (∀ {K : SSet.{u + 2}} [FunctorToTypes.Small.{u} K]
      (p : K ⟶ (largePrRKappa.{u} κ : SSet.{u + 2})),
      ∃ c : simplicialJoin (Δ[0] : SSet.{u + 2}) K ⟶ (largePrRKappa.{u} κ : SSet.{u + 2}),
        simplicialJoinInr _ K ≫ c = p ∧ IsLimitDiagram c) ∧
      PreservesSmallLimitDiagrams.{u} (largePrRKappa.{u} κ).ι :=
  largePrRKappa_hasSmallLimits_and_preserves_of_prR hκ
    (prR_isClosedUnderSmallLimitDiagrams h3 h17)

end

end HigherToposTheory
