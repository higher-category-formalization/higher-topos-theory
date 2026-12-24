module

import HigherToposTheory

/-!
# Public root API regression test for HTT Notation 5.4.2.12

Checks that importing only the root module `HigherToposTheory` exposes all public declarations
of `HigherToposTheory.Chapter5.AccessibleFunctorCategories` (`accessibleFunctors`,
`accessibleFunctorsComp`, `accessibleFunctorsVertexEquiv`, `accessibleFunctorsEdgeEquiv`, etc.)
and exercises them directly at the root import boundary.
-/

open CategoryTheory HigherToposTheory MonoidalCategory Opposite SSet
open scoped Simplicial

namespace HigherToposTheoryTests.AccessibleFunctorCategoriesPublic

example : List Lean.Name := [
  ``AccessibleFunctors.isSmallKappaContinuous_of_le,
  ``AccessibleFunctors.isSmallKappaContinuous_id,
  ``AccessibleFunctors.isSmallKappaContinuous_comp,
  ``AccessibleFunctors.isSmallKappaContinuous_comp_max,
  ``AccessibleFunctors.isSmallKappaContinuous_of_areHomotopic,
  ``AccessibleFunctors.isSmallKappaContinuous_of_categoricalEquivalences,
  ``AccessibleFunctors.quasicategory_of_isAccessible,
  ``AccessibleFunctors.exists_hasSmallKappaFilteredColimits_of_isAccessible,
  ``AccessibleFunctors.IsAccessibleFunctor,
  ``AccessibleFunctors.isAccessibleFunctor_iff,
  ``AccessibleFunctors.IsAccessibleFunctor.eventually_continuous,
  ``AccessibleFunctors.IsAccessibleFunctor.of_areHomotopic,
  ``AccessibleFunctors.isAccessibleFunctor_iff_of_areHomotopic,
  ``AccessibleFunctors.IsAccessibleFunctor.id,
  ``AccessibleFunctors.IsAccessibleFunctor.id_of_accessible,
  ``AccessibleFunctors.IsAccessibleFunctor.comp,
  ``AccessibleFunctors.IsAccessibleFunctor.of_categoricalEquivalences,
  ``AccessibleFunctors.IsAccessibleFunctor.of_isCategoricalEquivalence,
  ``accessibleFunctorProperty,
  ``accessibleFunctors,
  ``accessibleFunctors_quasicategory,
  ``isFullyFaithful_accessibleFunctors_ι,
  ``isClosedUnderIsomorphisms_accessibleFunctorProperty,
  ``mem_accessibleFunctors_of_iso,
  ``mem_accessibleFunctors_obj_zero,
  ``mem_accessibleFunctors_obj_zero_iff_functionSpace,
  ``mem_accessibleFunctors_obj,
  ``mem_accessibleFunctors_obj_one,
  ``accessibleFunctorsVertexEquiv,
  ``accessibleFunctorsVertexEquiv_apply_val,
  ``accessibleFunctorsVertexEquiv_symm_val,
  ``accessibleFunctorsEdgeEquiv,
  ``accessibleFunctorsIdVertex,
  ``functorSimplicialSetComp,
  ``functorSimplicialSetVertexEquiv_comp,
  ``accessibleFunctorsComp,
  ``accessibleFunctorsComp_ι,
  ``accessibleFunctorsComp_vertex,
  ``accessibleFunctorsPre,
  ``accessibleFunctorsPre_ι,
  ``accessibleFunctorsPost,
  ``accessibleFunctorsPost_ι]

/-- Direct public-API check: given accessible quasicategories `C, D, E`, `Fun^A(C, D)` is a
quasicategory, admits internal composition with `Fun^A(D, E)`, contains `𝟙 C`, and is replete
under natural equivalence. -/
noncomputable example {C D E : SSet.{v}} [D.Quasicategory] [E.Quasicategory]
    (hC : IsAccessibleQuasicategory.{u, v} C)
    (F : C ⟶ D) (G : D ⟶ E)
    (hF : AccessibleFunctors.IsAccessibleFunctor.{u, v} F)
    (hG : AccessibleFunctors.IsAccessibleFunctor.{u, v} G) :
    (accessibleFunctors.{u, v} C D : SSet.{v}).Quasicategory ∧
      SimplicialMap.IsFullyFaithful (accessibleFunctors.{u, v} C D).ι ∧
      (accessibleFunctorsVertexEquiv.{u, v} C E
        ((accessibleFunctorsComp.{u, v} C D E).app (op ⦋0⦌)
          (((accessibleFunctorsVertexEquiv.{u, v} C D).symm ⟨F, hF⟩,
            (accessibleFunctorsVertexEquiv.{u, v} D E).symm ⟨G, hG⟩) :
            ((accessibleFunctors.{u, v} C D : SSet.{v}) ⊗
              (accessibleFunctors.{u, v} D E : SSet.{v})) _⦋0⦌))).val = F ≫ G ∧
      (accessibleFunctorsVertexEquiv.{u, v} C C (accessibleFunctorsIdVertex hC)).val = 𝟙 C := by
  refine ⟨inferInstance, isFullyFaithful_accessibleFunctors_ι C D, ?_, ?_⟩
  · exact (accessibleFunctorsComp_vertex.{u, v} C D E _).trans (by simp)
  · simp [accessibleFunctorsIdVertex]

end HigherToposTheoryTests.AccessibleFunctorCategoriesPublic
