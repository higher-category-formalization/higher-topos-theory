module

import all HigherToposTheory.Chapter7.HypercoverPointedSource.PointedProbeCocone
import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalStrictSphereProbeIndexReadback
import all HigherToposTheory.Chapter7.HypercoverPointedSource.LiftedPointedConeLeg

/-! Restrict the pointed probe cocone to the literal strict
marked arrows. The original compact test still gives a colimit. -/

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open HypercoverIndex HoyoisLocalizedComparison

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 175000

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C}
  (K : KanCat.{u}) (a : HypercoverIndex.Index (HypercoverIndex.ObjectClass.split J X)) (v : a.obj.left ⟶ constantCoefficient K.obj)
  (l : CoherentPointedReindexing.Lift (actualSourceCoconeBasepoint K a v)) (n : ℕ)

private abbrev sourceLiftedPointedCone :=
  liftPointedRightCone.{u+2} (sourcePointedRightCone K a v l)

private abbrev originalMarkedProbeCocone :=
  (pointedProbeCocone (D := liftedMarkedSlice a) (sourceLiftedPointedCone K a v l) n).whisker
    (strictSphereProbeIndex a)

private abbrev originalMarkedProbeDiagram :=
  strictSphereProbeIndex a ⋙ mapHomotopyCategory (colimitConeDiagram (sourceLiftedPointedCone K a v l)) ⋙
    originalProbeFunctor.{u} n

/-- The source sphere cocone remains colimiting over the original
ordinary marks, with the compact probe applied to its pointed edges. -/
def isColimit_originalMarkedProbeCocone : IsColimit (originalMarkedProbeCocone K a v l n) := by
  let : (strictSphereProbeIndex a).Final := strictSphereProbeIndex_final a
  exact (Functor.Final.isColimitWhiskerEquiv (strictSphereProbeIndex a) _).symm
    (isColimit_pointedProbeCocone (D := liftedMarkedSlice a) (sourceLiftedPointedCone K a v l) n
      (isColimit_markedSphereProbeComponents K a v l n))

private abbrev liftedStrictMarkVertex (j : MarkedSource a) : (liftedMarkedSlice a) _⦋0⦌ :=
  ULift.up (strictMarkVertex a j)

private theorem strictSphereProbeIndex_obj (j : MarkedSource a) :
    (strictSphereProbeIndex a).obj (op j) = HomotopyCategory.mk (liftedStrictMarkVertex a j) := rfl

end
end HigherToposTheory.HoyoisEquivalenceRecognition
