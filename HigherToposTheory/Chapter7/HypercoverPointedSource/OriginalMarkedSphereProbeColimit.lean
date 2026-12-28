module

import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalPointedSourceColimit
import all HigherToposTheory.Chapter7.HypercoverPointedSource.CompactSphere
import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalMarkedRightCone
import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalMarkedSliceFiltered
import all HigherToposTheory.Chapter7.HypercoverPointedSource.MarkedSliceSimplexReadback
import all HigherToposTheory.Chapter7.HypercoverPointedSource.StrictMarkedSourceIndex
import all HigherToposTheory.Chapter7.HypercoverPointedSource.ActualPointedSourceCone
import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.DisplayedFullComponentCocone
import all HigherToposTheory.Chapter5.CoherentPointedReindexing
import all HigherToposTheory.Chapter5.AdjointCompactObjects
import HigherToposTheory.Chapter7.SpaceColimitComponents

/-! Mapping the compact pointed sphere into the original source cone and
taking components gives a colimit on the exact same marked slice. -/

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open HoyoisLocalizedComparison HoyoisDegreeZero

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 180000

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C}
  (K : KanCat.{u}) (a : HypercoverIndex.Index (HypercoverIndex.ObjectClass.split J X)) (v : a.obj.left ⟶ constantCoefficient K.obj)

private theorem coherentMarkedSlice_small : FunctorToTypes.Small.{u + 1} (coherentMarkedSlice a) := by
  intro d
  obtain ⟨⟨n⟩⟩ := d
  exact small_of_injective (f := fun x : (coherentMarkedSlice a) _⦋n⦌ =>
    SSet.yonedaEquiv (markedSliceSimplexChart (originalLiftedStage a) n x).val)
    (fun _ _ h => (markedSliceSimplexChart (originalLiftedStage a) n).injective
      (Subtype.ext (SSet.yonedaEquiv.injective h)))

private theorem coherentMarkedSlice_filtered_smallCardinal :
    HigherToposTheory.IsKappaFiltered (coherentMarkedSlice a) Cardinal.aleph0.{u + 1} := by
  apply (HigherToposTheory.isKappaFiltered_lift_iff.{u+2,u+1,u+2} _ _).1
  simpa only [Cardinal.lift_aleph0] using coherentMarkedSlice_filtered a

private abbrev liftedMarkedSlice := (SSet.uliftFunctor.{u + 3, u + 2}).obj (coherentMarkedSlice a)

private instance liftedMarkedSlice_quasicategory : (liftedMarkedSlice a).Quasicategory := by
  exact (quasicategory_ulift_iff _).2 (coherentMarkedSlice_filtered a).1

private abbrev markedSphereProbeCone
    (l : CoherentPointedReindexing.Lift (actualSourceCoconeBasepoint K a v)) (n : ℕ) :
    simplicialRightCone (liftedMarkedSlice a) ⟶ spaces.{u + 2} :=
  compactTestCone (pointedSourceSphere.{u+1} n) (sourcePointedRightCone K a v l)

private theorem markedSphereProbeCone_colimit
    (l : CoherentPointedReindexing.Lift (actualSourceCoconeBasepoint K a v)) (n : ℕ) :
    IsColimitDiagram (markedSphereProbeCone K a v l n) := by
  let := coherentMarkedSlice_small a
  exact (pointedSourceSphere_compact.{u+1} n).2 (coherentMarkedSlice_filtered_smallCardinal a)
    (sourcePointedRightCone K a v l) (sourcePointedRightCone_colimit K a v l)

/-- The component cocone of the compact test on the original pointed
source is an ordinary colimit cocone. -/
def isColimit_markedSphereProbeComponents
    (l : CoherentPointedReindexing.Lift (actualSourceCoconeBasepoint K a v)) (n : ℕ) :
    IsColimit (spaceComponentsCocone (K := liftedMarkedSlice a) (markedSphereProbeCone K a v l n)) :=
  isColimit_spaceComponentsCocone (K := liftedMarkedSlice a) (markedSphereProbeCone_colimit K a v l n)

end
end HigherToposTheory.HoyoisEquivalenceRecognition
