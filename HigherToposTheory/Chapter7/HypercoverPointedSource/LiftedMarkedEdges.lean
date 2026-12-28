module

import all HigherToposTheory.Chapter7.HypercoverPointedSource.LiftedStrictMarkedTriangle
import all HigherToposTheory.Chapter7.HypercoverPointedSource.MarkedStrictTriangleBoundary
import all HigherToposTheory.Chapter5.PrintedYonedaStrictSectionEquivalence
import all HigherToposTheory.Chapter3.EnrichedTransformationHomotopy
import all HigherToposTheory.Chapter2.CoherentNerveEdge
import HigherToposTheory.Chapter1.SimplicialNerveHomotopyCategory

/-! Ordinary marked arrows match the actual coherent nerve universe
comparison with the prescribed lifted point. -/

open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial HigherToposTheory.HypercoverExInfinity

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open HypercoverIndex CoherentHypercoverIndex

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 150000

private abbrev Und (D : SmallSimplicialCategory.{u}) := ForgetEnrichment SSet.{u} D

private def strictCoherentEdge {D : SmallSimplicialCategory.{u}} {x y : Und D}
    (f : x ⟶ y) : CoherentNerveEdge (C := D) x y :=
  ⟨SSet.yonedaEquiv.symm (simplicialNerveEdge f).edge, by
    constructor
    · exact (coherentNerveEdge_source _).trans (by rw [Equiv.apply_symm_apply]; rfl)
    · exact (coherentNerveEdge_target _).trans (by rw [Equiv.apply_symm_apply]; rfl)⟩

private theorem strictCoherentEdge_point {D : SmallSimplicialCategory.{u}} {x y : Und D}
    (f : x ⟶ y) : coherentNerveEdgeEquiv (C := D) x y (strictCoherentEdge f) = pointOf f :=
  coherentNerveEdgeEquiv_ordinary f (strictCoherentEdge f) (Equiv.apply_symm_apply _ _)

attribute [local instance] LocalModelStructure.diagramSimplicialEnrichment

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C}

private abbrev KIndex := KanIndex (ObjectClass.split J X)
private abbrev D₀ := D (J := J) (X := X)

private theorem liftedMarkPoint {a b : Index (ObjectClass.split J X)} (r : a ⟶ b) :
    pointOf (D := D₀ (J := J) (X := X)) (liftOrdinalMap r) =
      ULift.up (SSet.unitHomEquiv _ (eHomEquiv SSet.{u} (C := KIndex (J := J) (X := X))
        (X := complete a) (Y := complete b) r)) := rfl

/-- The literal strict edge of the lifted original arrow descends to
the original edge under the native nerve comparison. -/
theorem liftedMarkedEdge_nerve {a b : Index (ObjectClass.split J X)} (r : a ⟶ b) :
    (strictCoherentEdge (D := D₀ (J := J) (X := X)) (liftOrdinalMap r)).val ≫
      (simplicialNerveEnrichmentULiftIso.{u,u+1} (KIndex (J := J) (X := X))).hom =
      ordinaryIntervalEdge (C := KIndex (J := J) (X := X)) (a := complete a) (b := complete b) r := by
  let e := coherentNerveEdgeEquiv (C := D₀ (J := J) (X := X)) (complete a) (complete b)
  have h := (strictCoherentEdge_point (D := D₀ (J := J) (X := X)) (liftOrdinalMap r)).trans
    (liftedMarkPoint r)
  have h' := (congrArg e.symm h).symm.trans (Equiv.symm_apply_apply e _)
  have hL := ordinaryIntervalEdge_lift (C := KIndex (J := J) (X := X)) (a := complete a)
    (b := complete b) r
  exact (congrArg (fun f : CoherentNerveEdge (C := D₀ (J := J) (X := X))
    (complete a) (complete b) => f.val ≫ (simplicialNerveEnrichmentULiftIso.{u,u+1}
      (KIndex (J := J) (X := X))).hom) h'.symm).trans hL

end
end HigherToposTheory.HoyoisEquivalenceRecognition
