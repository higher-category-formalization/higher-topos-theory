module

public import HigherToposTheory.Chapter5.FixedShapeLimitCompletion
public import HigherToposTheory.Chapter5.LiteralAccessibleProducts
import HigherToposTheory.Chapter5.AccessibilityOfAdjoints
import HigherToposTheory.Chapter5.PresentableFunctorQuasicategories
import all HigherToposTheory.Chapter5.LocallySmallQuasicategories

/-!
# Accessibility of the original full subcategory of limit cones

This is the limit clause of
[HTT Example 5.4.7.9](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=470),
April 2017, printed p. 452. The proof uses the equivalence with the base
diagram category and the right adjunction for the full inclusion.

See [Yonoha's receiver notes on Hub #3813](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3813)
for the scope of the statement and the example in sets where the inclusion
fails to preserve filtered colimits at the original accessibility rank.
-/

public section

open CategoryTheory MonoidalClosed SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

/-- If an accessible quasicategory admits limits of a small shape `K`, then the actual
full subcategory of limiting cones in `Fun(Δ[0] ⋆ K, C)` is accessible, and its literal
inclusion preserves small filtered colimits at some regular rank. -/
theorem IsIndAccessible.limitConeSubcategory
    {K C : SSet.{u + 1}} [FunctorToTypes.Small.{u} K] [C.Quasicategory]
    (hC : IsIndAccessible.{u} C)
    (hlim : ∀ f : K ⟶ C, ∃ c : simplicialJoin (Δ[0] : SSet.{u + 1}) K ⟶ C,
      simplicialJoinInr Δ[0] K ≫ c = f ∧ IsLimitDiagram c) :
    IsIndAccessibleSubcategory.{u} ((ihom (simplicialJoin (Δ[0] : SSet.{u + 1}) K)).obj C)
      (limitConeObjects K C) := by
  let J := simplicialJoin (Δ[0] : SSet.{u + 1}) K
  let X := (ihom J).obj C
  let P := limitConeObjects K C
  let D : SSet.{u + 1} := fullSubcategory X P
  let : FunctorToTypes.Small.{u} J := smallJoin (smallStdSimplex 0) inferInstance
  let : X.Quasicategory := functorSimplicialSet_quasicategory _ _
  let : D.Quasicategory := fullSubcategory_quasicategory P
  obtain ⟨_, q, _, _, _, _, hq, _, _, hAdj⟩ := exists_fixedShapeLimitCompletion hlim
  have hBase := hC.functorQuasicategory (K := K)
  have hX := hC.functorQuasicategory (K := J)
  have hD : IsIndAccessible.{u} D :=
    AccessibleFunctorsDefinition.isAccessible_iff_isIndAccessible.1
      (AccessibleFunctorsDefinition.IsAccessible.of_categoricalEquivalences hq.categoricalEquivalences
        (AccessibleFunctorsDefinition.isAccessible_iff_isIndAccessible.2 hBase))
  obtain ⟨κ, hκ⟩ := hD
  obtain ⟨μ, hμ⟩ := hX
  obtain ⟨τ, _, _, hτ⟩ :=
    IsQuasicategoryLeftAdjoint.exists_isSmallKappaContinuous_rightAdjoint.{u, 0}
      hAdj hκ.1 hμ.1 (isKappaAccessibleQuasicategoryInAmbient_iff.2 hκ.2)
      (isKappaAccessibleQuasicategoryInAmbient_iff.2 hμ.2)
  exact IsIndAccessibleSubcategory.of_isAccessible_and_isSmallKappaContinuous ⟨κ, hκ⟩ hτ

end HigherToposTheory
