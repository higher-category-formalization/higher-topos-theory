module

import all HigherToposTheory.Chapter7.HypercoverPointedSource.MarkedTriangleUniverse
import all HigherToposTheory.Chapter3.PointedSpacesClassifier
import all HigherToposTheory.Chapter1.CoherentRealizationOpposite
import all HigherToposTheory.Chapter4.IdempotentCoherence

/-! Reversing the ordinal does not replace the long-Hom interval:
it sends the direct path and the two-edge path to their reversals. -/

open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open NativeCoherentOpposite

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 135000

private theorem reverseTrianglePath :
    trianglePath.{u} ≫ (revForward ⦋2⦌).map (node (0 : Fin 3)) (node (2 : Fin 3)) =
      trianglePath.{u} := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp]
  let P := SimplicialThickening.Path (ULift.up.{u} (0 : Fin 3)) (ULift.up.{u} (2 : Fin 3))
  let : Quiver.IsThin P := fun a b =>
    ⟨fun ⟨f⟩ ⟨g⟩ => congrArg InducedCategory.homMk (Subsingleton.elim f g)⟩
  apply nerve.ext_of_isThin (C := P)
  funext i
  apply SimplicialThickening.Path.ext
  change (rev '' ((SSet.yonedaEquiv trianglePath.{u}).obj i).I) =
    ((SSet.yonedaEquiv trianglePath.{u}).obj i).I
  rw [trianglePath_set]
  fin_cases i
  · have hz : (⟨0, by decide⟩ : Fin 2) = 0 := rfl
    simp only [Fin.isValue, hz, ite_true, Set.image_insert_eq, Set.image_singleton]
    change ({ULift.up 2, ULift.up 0} : Set (ULift.{u} (Fin 3))) = {ULift.up 0, ULift.up 2}
    exact Set.pair_comm _ _
  · have hz : (⟨1, by decide⟩ : Fin 2) ≠ 0 := by decide
    simp only [Fin.isValue, ite_eq_right hz, Set.image_insert_eq, Set.image_singleton]
    change ({ULift.up 2, ULift.up 1, ULift.up 0} : Set (ULift.{u} (Fin 3))) =
      {ULift.up 0, ULift.up 1, ULift.up 2}
    ext z
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto

variable (B : Type (u + 1)) [Category.{u} B] [SimplicialCategory B]

private abbrev reversedKanTriangle (T : (SimplicialNerve B) _⦋2⦌) :=
  (simplicialNerveOppositeIso B).hom.app (op ⦋2⦌) (SSet.opObjEquiv.symm T)

/-- The opposite nerve comparison keeps the whole long-Hom interval,
with the two original vertices in opposite variance. -/
theorem nativeTriangleInterval_opposite (T : (SimplicialNerve B) _⦋2⦌) :
    nativeTriangleInterval (reversedKanTriangle B T) = nativeTriangleInterval T := by
  change trianglePath.{u} ≫ ((revForward ⦋2⦌).comp SSet.{u}
      (enrichedOppositeFunctor T)).map (node 0) (node 2) =
    trianglePath.{u} ≫ T.map (node 0) (node 2)
  change trianglePath.{u} ≫ (revForward ⦋2⦌).map (node 0) (node 2) ≫
    T.map (node 0) (node 2) = _
  exact (Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ T.map (node 0) (node 2)) reverseTrianglePath)

end
end HigherToposTheory.HoyoisEquivalenceRecognition
