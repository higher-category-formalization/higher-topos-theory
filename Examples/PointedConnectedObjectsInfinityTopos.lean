module

import HigherToposTheory.Chapter7.PointedConnectedObjectsInfinityTopos
import all Examples.EilenbergMacLaneObjects
import all Examples.GeometricMorphismHomotopyDimension
import all Examples.SpacesEffectiveEpimorphisms

/-!
# The group object of `B(ℤ/2)`

In the `∞`-topos of spaces let `v` be the classifying space `B(ℤ/2)` with its base point, a
connected pointed object. Its group object `p(v)`, the underlying groupoid of the Čech nerve of
`1 ⟶ B(ℤ/2)`, comes from a group object of the pointed discrete spaces `EM_0(𝒮)`. It is not trivial:
it is not equivalent to `p(w)` for a connected pointed object `w = (1 ⟶ x)` with `x` contractible.
Both statements hold for every `∞`-topos and are read off here from HTT Lemma 7.2.2.11.
-/

open CategoryTheory HigherToposTheory Opposite SSet
open LeanFormalizations.Quasicategories (IsFinal arrowEndpoint)
open HigherToposTheory.Examples.EilenbergMacLaneObjects
open HigherToposTheoryExamples.GeometricMorphismHomotopyDimension (spacesTopos)
open scoped Simplicial

namespace HigherToposTheory.Examples.PointedConnectedObjectsInfinityTopos

noncomputable section

/-- The functor `p` from connected pointed spaces to `Grp(𝒮)`. -/
abbrev cechGroup : (connectedPointedObjects spaces.{0} : SSet.{1}) ⟶
    (groupObjects spaces.{0} : SSet.{1}) :=
  cechUnderlyingGroupoidConnectedPointedToGroupObjects spacesTopos.connectivityAmbient

/-- The connected pointed space `B(ℤ/2)`. -/
def connectedB2 : (connectedPointedObjects spaces.{0} : SSet.{1}) _⦋0⦌ :=
  ⟨pointedB2, (mem_connectedPointedObjects_iff _).2
    isEilenbergMacLaneObject_pointedB2.connectedPointedObjectProperty⟩

-- The group object of `B(ℤ/2)` comes from a group object of the pointed discrete spaces.
example : ∃ H : (groupObjects (eilenbergMacLaneObjects spaces.{0} 0 : SSet.{1}) : SSet.{1}) _⦋0⦌,
    Nonempty (HomotopyCategory.mk ((groupObjects spaces.{0}).ι.app (op ⦋0⦌)
        ((eilenbergMacLaneGroupObjectsToGrp spacesTopos.connectivityAmbient 0).app (op ⦋0⦌) H)) ≅
      HomotopyCategory.mk ((groupObjects spaces.{0}).ι.app (op ⦋0⦌)
        (cechGroup.app (op ⦋0⦌) connectedB2))) := by
  have := spacesTopos.connectivityAmbient.quasicategory
  let v : (eilenbergMacLaneObjects spaces.{0} 1 : SSet.{1}) _⦋0⦌ :=
    ⟨pointedB2, mem_eilenbergMacLaneObjects_iff.2 isEilenbergMacLaneObject_pointedB2⟩
  have h := Functor.obj_mem_essImage (mapHomotopyCategory
    ((eilenbergMacLaneObjects spaces.{0} 1).ι ≫ cechUnderlyingGroupoid spaces.{0}
      spacesTopos.connectivityAmbient.hasZeroTruncationLimits)) (HomotopyCategory.mk v)
  rw [spacesTopos.essImage_eilenbergMacLaneObjects_eq_groupObjects le_rfl] at h
  obtain ⟨H, ⟨e⟩⟩ := h
  exact ⟨HomotopyCategory.objEquiv H, ⟨e⟩⟩

-- It is not the group object of a contractible pointed space.
example (w : (connectedPointedObjects spaces.{0} : SSet.{1}) _⦋0⦌)
    (hw : IsFinal spaces.{0} ((arrowEndpoint spaces.{0} 1).app (op ⦋0⦌) w.1)) :
    IsEmpty (HomotopyCategory.mk (cechGroup.app (op ⦋0⦌) w) ≅
      HomotopyCategory.mk (cechGroup.app (op ⦋0⦌) connectedB2)) := by
  have := spacesTopos.connectivityAmbient.quasicategory
  refine ⟨fun e ↦ not_isFinal_xB2 ?_⟩
  have : (mapHomotopyCategory cechGroup).IsEquivalence :=
    spacesTopos.isCategoricalEquivalence_connectedPointed_groupObjects
      |>.isEquivalence_mapHomotopyCategory
  let e' : HomotopyCategory.mk w ≅ HomotopyCategory.mk connectedB2 :=
    (mapHomotopyCategory cechGroup).preimageIso e
  have i := (mapHomotopyCategory ((connectedPointedObjects spaces.{0}).ι ≫
    arrowEndpoint spaces.{0} 1)).mapIso e'
  have hx : (arrowEndpoint spaces.{0} 1).app (op ⦋0⦌) pointedB2 = xB2 :=
    LeanFormalizations.Quasicategories.arrowVertexOfEdge_endpoint_one _
  rw [← hx]
  exact (SimplicialMap.isHFinal_iff_isFinal _).1
    ((SimplicialMap.isHFinal_iff_of_homotopyCategoryIso i).1
      ((SimplicialMap.isHFinal_iff_isFinal _).2 hw))

end

end HigherToposTheory.Examples.PointedConnectedObjectsInfinityTopos
