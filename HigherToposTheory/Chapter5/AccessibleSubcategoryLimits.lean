module

public import HigherToposTheory.Chapter5.SubcategoryLimitClosureComplete

import HigherToposTheory.Chapter5.PresentableJoyalPullbacks

/-!
# Unconditional small limits and Remark 5.4.7.13 for accessible ∞-categories

Completes the second bullet of
[HTT Remark 5.4.7.13](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=471)
(April 9, 2017, printed p. 453) unconditionally for the subcategory
`accessibleSubcategory.{u} ⊆ largeCatInfinity.{u}` of accessible ∞-categories
(HTT Definition 5.4.2.1) and accessible functors (HTT Definition 5.4.2.5).

This discharges the `SatisfiesHomotopyPullbackLimitCriterion` premise of
`HigherToposTheory.SubcategoryLimitClosureComplete.accessibleSubcategory_smallLimits_of_homotopyPullback`
using the already-mounted unconditional **HTT Proposition 5.4.6.6** provider
`HigherToposTheory.literalAccessibleJoyalPullbackStatement.{u}`
(`HigherToposTheory/Chapter5/PresentableJoyalPullbacks.lean`).

## Main results

- `accessibleSubcategory_satisfiesHomotopyPullbackLimitCriterion`:
  Joyal homotopy pullback stability for `accessibleSubcategory.{u}` (HTT Proposition 5.4.6.6).
- `accessibleSubcategory_admitsSmallLimitsOfSize`:
  `accessibleSubcategory.{u}.subcomplex` admits all `u`-small limits (HTT Proposition 5.4.7.3 /
  Remark 5.4.7.13, Hypothesis (a)).
- `accessibleSubcategory_preservesSmallLimitsOfSize_ι`:
  the inclusion `accessibleSubcategory.{u}.subcomplex.ι` into `largeCatInfinity.{u}` preserves all
  `u`-small limits (HTT Proposition 5.4.7.3 / Remark 5.4.7.13, Hypothesis (a)).
- `accessibleSubcategory_isClosedUnderSmallLimitDiagrams`:
  `accessibleSubcategory.{u}.subcomplex` is closed under all `u`-small limit diagrams in
  `largeCatInfinity.{u}`.
- `accessibleSubcategory_remark_5_4_7_13`:
  **HTT Remark 5.4.7.13** (second bullet), combining Hypotheses (a), (b), and (c) of HTT
  Proposition 5.4.7.11 unconditionally for `accessibleSubcategory.{u}`.
-/

public section

open CategoryTheory SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.SubcategoryLimitClosureComplete

universe u

namespace HigherToposTheory.AccessibleSubcategoryLimits

noncomputable section

/-- **HTT Proposition 5.4.6.6 / Remark 5.4.7.13 (second bullet, homotopy pullback clause).**
`accessibleSubcategory.{u}` satisfies `SatisfiesHomotopyPullbackLimitCriterion` unconditionally:
for every Joyal homotopy Cartesian square of quasicategories in `SSet.{u + 1}` whose cospan
consists of accessible ∞-categories and accessible functors, the homotopy pullback is accessible,
both projections are accessible, and a functor from an accessible ∞-category into the homotopy
pullback is accessible if and only if both composites with the projections are accessible. -/
theorem accessibleSubcategory_satisfiesHomotopyPullbackLimitCriterion :
    accessibleSubcategory.{u}.SatisfiesHomotopyPullbackLimitCriterion := by
  intro P X B Y _ _ _ _ a b p q sq hX hB hY hp hq
  obtain ⟨hP, hdet⟩ := literalAccessibleJoyalPullbackStatement.{u} sq hX hB hY ⟨hX, hp⟩ ⟨hB, hq⟩
  have hProj :
      AccessibleFunctorsDefinition.IsAccessibleFunctor.{u} (𝟙 P ≫ a) ∧
        AccessibleFunctorsDefinition.IsAccessibleFunctor.{u} (𝟙 P ≫ b) :=
    (hdet hP (𝟙 P)).1 (AccessibleFunctorsDefinition.IsAccessibleFunctor.id hP)
  rw [Category.id_comp, Category.id_comp] at hProj
  refine ⟨hP, hProj.1.2, hProj.2.2, fun Z _ hZ F ↦ ?_⟩
  rw [accessibleSubcategory_hom_iff_isAccessibleFunctor hZ F,
    accessibleSubcategory_hom_iff_isAccessibleFunctor hZ (F ≫ a),
    accessibleSubcategory_hom_iff_isAccessibleFunctor hZ (F ≫ b)]
  exact hdet hZ F

/-- **HTT Remark 5.4.7.13 (second bullet), Hypothesis (a) (existence of all `u`-small limits).**
The subcategory `accessibleSubcategory.{u}.subcomplex ⊆ largeCatInfinity.{u}` of accessible
∞-categories and accessible functors admits all `u`-small limits. -/
theorem accessibleSubcategory_admitsSmallLimitsOfSize :
    AdmitsSmallLimitsOfSize.{u, u + 2} (accessibleSubcategory.{u}.subcomplex : SSet.{u + 2}) :=
  (accessibleSubcategory_smallLimits_of_homotopyPullback.{u}
    accessibleSubcategory_satisfiesHomotopyPullbackLimitCriterion.{u}).1

/-- **HTT Remark 5.4.7.13 (second bullet), Hypothesis (a) (preservation of all `u`-small limits).**
The inclusion `accessibleSubcategory.{u}.subcomplex.ι` into `largeCatInfinity.{u}` preserves all
`u`-small limits. -/
theorem accessibleSubcategory_preservesSmallLimitsOfSize_ι :
    PreservesSmallLimitsOfSize.{u, u + 2} accessibleSubcategory.{u}.subcomplex.ι :=
  (accessibleSubcategory_smallLimits_of_homotopyPullback.{u}
    accessibleSubcategory_satisfiesHomotopyPullbackLimitCriterion.{u}).2.1

/-- **HTT Remark 5.4.7.13 (second bullet), Hypothesis (a) (`IsClosedUnderSmallLimitDiagrams`).**
`accessibleSubcategory.{u}.subcomplex` is closed under all `u`-small limit diagrams in
`largeCatInfinity.{u}`. -/
theorem accessibleSubcategory_isClosedUnderSmallLimitDiagrams :
    IsClosedUnderSmallLimitDiagrams.{u} accessibleSubcategory.{u}.subcomplex :=
  (accessibleSubcategory_smallLimits_of_homotopyPullback.{u}
    accessibleSubcategory_satisfiesHomotopyPullbackLimitCriterion.{u}).2.2

/-- **HTT Remark 5.4.7.13.** Complete Hypotheses (a), (b), and (c) of HTT Proposition 5.4.7.11
for the second bullet (`accessibleSubcategory.{u}`, accessible ∞-categories and accessible
functors): `accessibleSubcategory.{u}.subcomplex` admits all `u`-small limits, its inclusion
into `largeCatInfinity.{u}` preserves all `u`-small limits, and `accessibleSubcategory.{u}`
satisfies the arrow-object and arrow-morphism criteria. -/
theorem accessibleSubcategory_remark_5_4_7_13 :
    AdmitsSmallLimitsOfSize.{u, u + 2} (accessibleSubcategory.{u}.subcomplex : SSet.{u + 2}) ∧
    PreservesSmallLimitsOfSize.{u, u + 2} accessibleSubcategory.{u}.subcomplex.ι ∧
    accessibleSubcategory.{u}.SatisfiesArrowObjectCriterion ∧
    accessibleSubcategory.{u}.SatisfiesArrowMorphismCriterion :=
  ⟨accessibleSubcategory_admitsSmallLimitsOfSize.{u},
    accessibleSubcategory_preservesSmallLimitsOfSize_ι.{u},
    accessibleSubcategory_satisfiesArrowObjectCriterion.{u},
    accessibleSubcategory_satisfiesArrowMorphismCriterion.{u}⟩

end

end HigherToposTheory.AccessibleSubcategoryLimits
