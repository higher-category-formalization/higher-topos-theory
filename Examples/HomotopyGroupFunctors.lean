module

import HigherToposTheory.Chapter5.PresheafRecognition
import HigherToposTheory.Chapter7.HomotopyGroupFunctors
import all Examples.EilenbergMacLaneObjects
import all Examples.GeometricMorphismHomotopyDimension
import all Examples.HomotopyGroupLoopObjects

/-!
# The functor `π₁` on all pointed spaces

There is a functor `π₁ : 𝒮_* ⟶ 𝒮_*` on all pointed objects of the `∞`-topos of spaces. It is not
trivial: its value at the classifying space `B(ℤ/2)` is a discrete space which is not contractible.
The value is computed after restriction along the inclusion `EM₁(𝒮) ⟶ 𝒮_*` of the Eilenberg-MacLane
objects of degree `1`.
-/

open CategoryTheory HigherToposTheory Opposite SSet
open LeanFormalizations.Quasicategories (IsFinal arrowEndpoint)
open HigherToposTheory.Examples.EilenbergMacLaneObjects
open HigherToposTheory.Examples.HomotopyGroupLoopObjects
open HigherToposTheoryExamples.GeometricMorphismHomotopyDimension (spacesTopos)
open scoped Simplicial

namespace HigherToposTheory.Examples.HomotopyGroupFunctors

noncomputable section

example (k : (∂Δ[2] : SSet.{1}) _⦋0⦌) :
    letI := spacesTopos.connectivityAmbient.quasicategory
    ∃ P : (pointedObjects spaces.{0} : SSet.{1}) ⟶ (pointedObjects spaces.{0} : SSet.{1}),
      IsPointedHomotopyGroupFunctor 1 k (𝟙 _) P ∧
      ∃ v : (pointedObjects spaces.{0} : SSet.{1}) _⦋0⦌,
        IsTruncatedObject 0 ((P ≫ pointedObjectsTarget _).app (op ⦋0⦌) v) ∧
          ¬ IsFinal spaces.{0} ((P ≫ pointedObjectsTarget _).app (op ⦋0⦌) v) := by
  have hC := spacesTopos.connectivityAmbient
  have := hC.quasicategory
  obtain ⟨P, hP⟩ := spacesTopos.exists_homotopyGroupFunctor 1 k
  have hid := (hP (𝟙 _)).1
  rw [Category.id_comp] at hid
  let v : (pointedObjects spaces.{0} : SSet.{1}) _⦋0⦌ :=
    (Subcomplex.homOfLE (eilenbergMacLaneObjects_le_pointedObjects 1)).app (op ⦋0⦌) pointB2
  have hx : (pointedObjectsTarget spaces.{0}).app (op ⦋0⦌) v = xB2 :=
    LeanFormalizations.Quasicategories.arrowVertexOfEdge_endpoint_one _
  refine ⟨P, hid, v, hid.isTruncatedObject_zero hC v, fun hfin ↦ not_isFinal_xB2 ?_⟩
  -- Restrict `π₁` to the Eilenberg-MacLane objects of degree `1`. There it is the loop functor.
  have h := (hP (Subcomplex.homOfLE (eilenbergMacLaneObjects_le_pointedObjects 1))).2 fun z ↦
    (isEilenbergMacLaneObject_iff.1 (mem_eilenbergMacLaneObjects_iff.1 z.2)).2.1
  obtain ⟨i⟩ := (h.comp_right (pointedObjectsTarget spaces.{0})).nonempty_iso_app pointB2
  rw [← hx]
  refine isFinal_of_isFinal_loopObject hC v (hx ▸ isConnectedObject_xB2) ?_
  exact (isTruncatedObject_neg_two_iff_isFinal _).1 ((isTruncatedObject_iff_of_iso i (-2)).1
    ((isTruncatedObject_neg_two_iff_isFinal _).2 hfin))

end

end HigherToposTheory.Examples.HomotopyGroupFunctors
