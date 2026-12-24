module

import HigherToposTheory.Chapter7.HomotopyGroupLoopObjects
import HigherToposTheory.Chapter6.TruncationConnectivityDescent
import HigherToposTheory.Chapter7.ConnectedPointedObjects
import all HigherToposTheory.Chapter6.PullbackObjects
import all Examples.EilenbergMacLaneObjects
import all Examples.GeometricMorphismHomotopyDimension
import all Examples.ConnectiveMorphisms
import all Examples.SpacesEffectiveEpimorphisms

/-!
# The first homotopy group of `B(ℤ/2)`

In the `∞`-topos of spaces, the functor `L = π₁ : EM₁(𝒮) ⟶ 𝒮` on Eilenberg-MacLane objects of degree
`1` exists and is equivalent to the loop functor. It is not trivial: its value at the classifying
space `B(ℤ/2)` with its base point is not final. If it were, then the base point, a connected cover
of `B(ℤ/2)`, would be an equivalence.
-/

open CategoryTheory HigherToposTheory Opposite SSet
open LeanFormalizations.Quasicategories (IsFinal arrowEndpoint arrowVertexOfEdge)
open SSet.HomotopyCategory (homMk)
open HigherToposTheory.Examples.EilenbergMacLaneObjects
open HigherToposTheory.Examples.SpacesEffectiveEpimorphisms
open HigherToposTheoryExamples.GeometricMorphismHomotopyDimension (spacesTopos)
open scoped Simplicial

namespace HigherToposTheory.Examples.HomotopyGroupLoopObjects

noncomputable section

universe u

/-- A connected pointed object whose loop object is final is final. -/
theorem isFinal_of_isFinal_loopObject {C : SSet.{u}} [C.Quasicategory] (hC : ConnectivityAmbient C)
    (v : (pointedObjects C : SSet.{u}) _⦋0⦌)
    (hv : IsConnectedObject ((pointedObjectsTarget C).app (op ⦋0⦌) v))
    (h : IsFinal C ((loopObject C hC.hasZeroTruncationLimits ≫ pointedObjectsTarget C).app
      (op ⦋0⦌) v)) : IsFinal C ((pointedObjectsTarget C).app (op ⦋0⦌) v) := by
  obtain ⟨s, e₁, e₂, hs, hP⟩ := exists_isPullbackObject_loopObject_target
    (hL := hC.hasZeroTruncationLimits) hC.admitsFiniteColimits_op v
  obtain ⟨R, ls, β, hR, hRs⟩ := hP.exists_square (𝟙 _) e₁ e₂ (Category.comp_id _).symm
    (Category.comp_id _).symm
  have he₁ : IsEffectiveEpimorphism e₁ :=
    (hC.isEffectiveEpimorphism_pointed_iff_isConnectedObject hs e₁).2 hv
  have hls : IsTruncatedMorphism (-2) ls :=
    (isTruncatedObject_source_iff_isTruncatedMorphism
      ((isTruncatedObject_neg_two_iff_isFinal _).2 hs) ls).1
        ((isTruncatedObject_neg_two_iff_isFinal _).2 h)
  have he₂ : IsTruncatedMorphism (-2) e₂ :=
    (isTruncatedMorphism_iff_of_pullbackSquare_effectiveEpimorphism
      hC.hasUniversalColimitsOfShape hC.exists_isInfinityColimit hR hRs.left.symm hRs.top.symm
        hRs.bottom.symm hRs.right.symm he₁ (-2)).2 hls
  have := (isTruncatedMorphism_neg_two_iff_isIso e₂).1 he₂
  exact (isTruncatedObject_neg_two_iff_isFinal _).1
    ((isTruncatedObject_iff_of_iso (asIso (homMk e₂)) (-2)).1
      ((isTruncatedObject_neg_two_iff_isFinal _).2 hs))

/-- `K(ℤ/2, 1)`, the pointed space `B(ℤ/2)`. -/
def pointB2 : (eilenbergMacLaneObjects spaces.{0} 1 : SSet.{1}) _⦋0⦌ :=
  ⟨pointedB2, mem_eilenbergMacLaneObjects_iff.2 isEilenbergMacLaneObject_pointedB2⟩

-- The functor `π₁` on Eilenberg-MacLane objects of degree `1` has a value which is not trivial.
example (k : (∂Δ[2] : SSet.{1}) _⦋0⦌) :
    ∃ L : (eilenbergMacLaneObjects spaces.{0} 1 : SSet.{1}) ⟶ spaces.{0},
      IsPointedSphereHomotopyGroup 1 k
        (Subcomplex.homOfLE (eilenbergMacLaneObjects_le_pointedObjects 1)) L ∧
      IsTruncatedObject 0 (L.app (op ⦋0⦌) pointB2) ∧
      ¬ IsFinal spaces.{0} (L.app (op ⦋0⦌) pointB2) := by
  have := spacesTopos.connectivityAmbient.quasicategory
  obtain ⟨L, hL, ⟨i⟩⟩ :=
    spacesTopos.exists_sphereHomotopyGroup_eilenbergMacLaneObjects 1 k
  let v : (pointedObjects spaces.{0} : SSet.{1}) _⦋0⦌ :=
    (Subcomplex.homOfLE (eilenbergMacLaneObjects_le_pointedObjects 1)).app (op ⦋0⦌) pointB2
  have j := (mapHomotopyCategory (evalAtVertex pointB2 spaces.{0})).mapIso i
  change
    HomotopyCategory.mk
        ((evalAtVertex pointB2 _).app (op ⦋0⦌) (functionSpaceVertexEquiv _ _ _)) ≅
      HomotopyCategory.mk
        ((evalAtVertex pointB2 _).app (op ⦋0⦌) (functionSpaceVertexEquiv _ _ _)) at j
  rw [evalAtVertex_app_functionSpaceVertexEquiv, evalAtVertex_app_functionSpaceVertexEquiv] at j
  have hx : (pointedObjectsTarget spaces.{0}).app (op ⦋0⦌) v = xB2 :=
    LeanFormalizations.Quasicategories.arrowVertexOfEdge_endpoint_one _
  have h₁ : IsTruncatedObject 1 xB2 :=
    ((isEilenbergMacLaneObject_arrowVertexOfEdge_iff _).1 isEilenbergMacLaneObject_pointedB2).2.1
  refine ⟨L, hL, (isTruncatedObject_iff_of_iso j 0).1 ?_, fun h ↦ not_isFinal_xB2 ?_⟩
  · exact isTruncatedObject_iteratedLoopObject_target (k := 0)
      spacesTopos.connectivityAmbient.admitsFiniteColimits_op (by simp) 1 v (by
        rw [hx, Nat.cast_one, zero_add]
        exact h₁)
  · rw [← hx]
    refine isFinal_of_isFinal_loopObject spacesTopos.connectivityAmbient v
      (hx ▸ isConnectedObject_xB2) ?_
    refine (isTruncatedObject_neg_two_iff_isFinal _).1 ((isTruncatedObject_iff_of_iso j (-2)).2
      ((isTruncatedObject_neg_two_iff_isFinal _).2 h))

end

end HigherToposTheory.Examples.HomotopyGroupLoopObjects
