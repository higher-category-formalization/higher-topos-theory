module
import HigherToposTheory.Chapter5.OrdinarySiftedCategories
import HigherToposTheory.Chapter5.ReflexiveCoequalizers

/-!
Narrow-import witnesses for HTT Warning 5.5.8.2 and Remark 5.5.8.5.
-/

open CategoryTheory Limits Opposite HigherToposTheory

universe u v

namespace OrdinarySiftedCategoriesImportTests

-- The converse of `isSifted_of_isSifted_nerve` fails.
example : ¬ ∀ (C : Type) [SmallCategory C],
    CategoryTheory.IsSifted C → HigherToposTheory.IsSifted (nerve C) :=
  fun h ↦ not_isSifted_nerve_walkingReflexivePair (h _ isSifted_walkingReflexivePair)

-- The cofork of a cocone unfolds.
example {C : Type u} [Category.{v} C] {X : SimplicialObject C} (c : Cocone X) :
    (faceCofork c).π = c.ι.app (op (SimplexCategory.mk 0)) :=
  rfl

end OrdinarySiftedCategoriesImportTests

/-! Resolve these names explicitly to keep the name checks. -/
example : List Lean.Name := [
  ``HigherToposTheory.IsWeaklyContractible.exists_homotopy_const,
  ``HigherToposTheory.kanComplex_nerve_of_isGroupoid,
  ``HigherToposTheory.nonempty_natTrans_of_homotopy_nerveMap,
  ``HigherToposTheory.exists_iso_const_of_isWeaklyContractible_nerve,
  ``HigherToposTheory.isConnected_of_isWeaklyContractible_nerve,
  ``HigherToposTheory.isSifted_of_isSifted_nerve,
  ``HigherToposTheory.nonempty_isColimit_iff_faceCofork,
  ``HigherToposTheory.isReflexivePair_faces,
  ``HigherToposTheory.isColimitDiagram_nerveCoconeDiagram_iff_faceCofork]
