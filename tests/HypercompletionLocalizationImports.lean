module

import HigherToposTheory.Chapter6.HypercompletionLocalization

/-!
Import and exposure check for `HigherToposTheory.Chapter6.HypercompletionLocalization`.
-/

open CategoryTheory HigherToposTheory Opposite SSet
open scoped Simplicial

universe u

example : List Lean.Name := [
  ``IsQuasicategoryLeftAdjoint.forall_mem_hypercompletion_iff,
  ``IsInfinityTopos.reflectsIsoOnMonomorphisms_of_isTruncatedObject,
  ``IsAccessibleLeftExactLocalization.isCotopologicalLocalization_of_isTruncatedObject,
  ``IsAccessibleLeftExactLocalization.isInfinityTopos,
  ``IsAccessibleLeftExactLocalization.isCotopologicalLocalization_hypercompleteObjects,
  ``IsAccessibleLeftExactLocalization.isIso_homMk_map_iff_isNConnective_top,
  ``IsAccessibleLeftExactLocalization.infinityConnectiveEdges_eq_arrowsInvertedBy,
  ``IsAccessibleLeftExactLocalization.isStronglySaturated_infinityConnectiveEdges,
  ``IsInfinityTopos.exists_isAccessibleLeftExactLocalization_hypercompleteObjects,
  ``IsNConnectiveObject.isFinal_of_hypercompletion_eq_top,
  ``IsAccessibleLeftExactLocalization.isNConnective_top_map_ι,
  ``IsAccessibleLeftExactLocalization.hypercompletion_hypercompletion_eq_top,
  ``IsAccessibleLeftExactLocalization.isFinal_of_isNConnectiveObject_top,
  ``functionSpaceVertexEquiv_mem_geometricFunctors_iff,
  ``mem_geometricFunctors_iff_exists_geometricMorphism,
  ``geometricFunctorsHypercompletionMap_ι,
  ``isIso_geometricFunctorsHypercompletionMap]

-- The hypercomplete objects are the vertices of the source definition of the hypercompletion.
example (C : SSet.{u}) : fullSubcategory C (hypercompleteObjects C) = hypercompletion C := rfl

-- The definition of `Fun_*(Y, X)` is exposed: its vertices have a left exact left adjoint.
example (Y X : SSet.{u}) (G : (geometricFunctors Y X : SSet.{u}) _⦋0⦌) :
    ∃ F : X ⟶ Y, IsLeftExact F :=
  let ⟨F, _, hF⟩ := (mem_fullSubcategory_obj_zero _ G.1).1 G.2
  ⟨F, hF⟩
