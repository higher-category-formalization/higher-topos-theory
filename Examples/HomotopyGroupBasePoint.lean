module

import HigherToposTheory.Chapter7.HomotopyGroupBasePoint
import all Examples.EilenbergMacLaneObjects
import all Examples.GeometricMorphismHomotopyDimension
import all Examples.HomotopyGroupLoopObjects
import all Examples.SpacesEffectiveEpimorphisms

/-!
# The pointed set `π₁(B(ℤ/2))`

In the `∞`-topos of spaces let `v : 1 ⟶ x` be the classifying space `B(ℤ/2)` with its base point.
Let `b : id_x ⟶ t` be the homotopy group `π₁(x)` of Definition 6.5.1.1 of HTT, a pointed object of
the slice over `x`. The pullback of `b` along `v` is a morphism `1 ⟶ π₁(x, v)`. It is not an
equivalence, so the pointed set `π₁(x, v)` has an element other than its base point.
-/

open CategoryTheory HigherToposTheory Opposite SSet
open LeanFormalizations.Quasicategories (IsFinal arrowEndpoint)
open SSet.HomotopyCategory (homMk)
open HigherToposTheory.Examples.EilenbergMacLaneObjects
open HigherToposTheory.Examples.HomotopyGroupLoopObjects
open HigherToposTheory.Examples.SpacesEffectiveEpimorphisms
open HigherToposTheoryExamples.GeometricMorphismHomotopyDimension (spacesTopos)
open scoped Simplicial

namespace HigherToposTheory.Examples.HomotopyGroupBasePoint

noncomputable section

/-- The pointed space `B(ℤ/2)`, as an object of `𝒮_*`. -/
abbrev pointedPointB2 : (pointedObjects spaces.{0} : SSet.{1}) _⦋0⦌ :=
  (Subcomplex.homOfLE (eilenbergMacLaneObjects_le_pointedObjects 1)).app (op ⦋0⦌) pointB2

-- The base point of `π₁(B(ℤ/2))` is not an equivalence.
example (k : (∂Δ[2] : SSet.{1}) _⦋0⦌)
    {t : (simplicialOvercategory (SSet.const ((arrowEndpoint spaces.{0} 1).app (op ⦋0⦌)
      pointedPointB2.1) : (Δ[0] : SSet.{1}) ⟶ spaces.{0})) _⦋0⦌}
    {b : Edge (overcategoryVertex (Edge.id _)) t} (hb : IsSphereHomotopyGroup 1 k b)
    (P : SlicePullback (SSet.const _) (SSet.const _)
      (SSet.yonedaEquiv.symm (arrowVertexEdge pointedPointB2.1).edge)) :
    ¬ IsIso (homMk (P.arrow b)) := by
  have hC := spacesTopos.connectivityAmbient
  have := hC.quasicategory
  intro hiso
  have h := (spacesTopos.isPointedHomotopyGroupFunctor_eilenbergMacLaneIteratedLoop
    1 k).isEquivalentArrow_vertex hC pointB2 hb P
  rw [eilenbergMacLaneIteratedLoop_ι hC 1] at h
  obtain ⟨-, j, -⟩ := h
  have hfin := P.isFinal_functor_id (isFinal_of_mem_pointedObjects pointedPointB2.2)
  have hx : (pointedObjectsTarget spaces.{0}).app (op ⦋0⦌) pointedPointB2 = xB2 :=
    LeanFormalizations.Quasicategories.arrowVertexOfEdge_endpoint_one _
  refine not_isFinal_xB2 ?_
  rw [← hx]
  refine isFinal_of_isFinal_loopObject hC pointedPointB2 (hx ▸ isConnectedObject_xB2) ?_
  exact (isTruncatedObject_neg_two_iff_isFinal _).1 ((isTruncatedObject_iff_of_iso
    ((asIso (homMk (P.arrow b))) ≪≫ j.symm) (-2)).1
      ((isTruncatedObject_neg_two_iff_isFinal _).2 hfin))

end

end HigherToposTheory.Examples.HomotopyGroupBasePoint
