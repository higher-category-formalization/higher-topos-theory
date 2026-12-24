module

import HigherToposTheory.Chapter7.NervePointedObjects

/-! Narrow-import check for `HigherToposTheory.Chapter7.NervePointedObjects`. -/

open CategoryTheory Limits Opposite SSet HigherToposTheory
open scoped Simplicial

universe u

/-- The object of `N(D)` underlying the pointed object given by `p : 1 ⟶ X` is `X`. -/
example (D : Type u) [SmallCategory D] (p : PointedObjectCategory D) :
    (pointedObjectsTarget (nerve D)).app (op ⦋0⦌)
        ((nervePointedObjectsIso D).hom.app (op ⦋0⦌) (nerveEquiv.symm p)) =
      nerveEquiv.symm p.obj.right :=
  (ConcreteCategory.congr_hom (congr_app (nervePointedObjectsIso_hom_target D) (op ⦋0⦌))
    (nerveEquiv.symm p)).trans (ComposableArrows.ext₀ rfl)

/-! Resolve all public declaration names explicitly. -/
example : List Lean.Name := [
  ``HigherToposTheory.PointedObjectCategory,
  ``HigherToposTheory.PointedObjectCategory.forget,
  ``HigherToposTheory.nerveArrowCategoryIso,
  ``HigherToposTheory.nerveArrowCategoryIso_hom_source,
  ``HigherToposTheory.nerveArrowCategoryIso_hom_target,
  ``HigherToposTheory.nervePointedObjectsIso,
  ``HigherToposTheory.nervePointedObjectsIso_hom_ι,
  ``HigherToposTheory.nervePointedObjectsIso_hom_target]
