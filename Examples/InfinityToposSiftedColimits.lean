module

import HigherToposTheory.Chapter5.ProductPreservingLocalization
import HigherToposTheory.Chapter5.SiftedSimplexCategory
import HigherToposTheory.Chapter6.OrdinarySimplicialObjects
import HigherToposTheory.Chapter7.InfinityToposSiftedColimits

/-!
An example for HTT Remark 5.5.8.12.

The opposite of the simplex category is sifted. So in an ∞-topos the geometric realization of
simplicial objects preserves finite products. In particular the realization of a product `U × V` of
simplicial objects is the product of the realizations.
-/

open CategoryTheory Opposite HigherToposTheory SSet
open scoped Simplicial

universe u

namespace InfinityToposSiftedColimitsExamples

/-- Geometric realization in an ∞-topos carries binary products of simplicial objects to
products. -/
theorem exists_realization_binaryProducts {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) :
    ∃ s : functorSimplicialSet (simplexCategoryNerve.{u + 1}).op X ⟶
        (colimitDiagrams (simplexCategoryNerve.{u + 1}).op X : SSet.{u + 1}),
      s ≫ colimitDiagramRestriction _ X = 𝟙 _ ∧
        ∀ p : simplicialLeftCone (nerve (Discrete (ULift.{u + 1} Bool))) ⟶
          functorSimplicialSet (simplexCategoryNerve.{u + 1}).op X,
          IsProductDiagram p → IsProductDiagram (p ≫ colimitFunctorFromSection s) := by
  have : FunctorToTypes.Small.{u} (simplexCategoryNerve.{u + 1}).op :=
    ProductPreservingLocalization.small_simplexCategoryNerve_op
  obtain ⟨s, hs, h⟩ := hX.exists_colimitFunctor_isProductDiagram_of_sifted
    (K := (simplexCategoryNerve.{u + 1}).op)
    isSifted_op_nerve_asSmall_simplexCategory
  exact ⟨s, hs, h _⟩

end InfinityToposSiftedColimitsExamples
