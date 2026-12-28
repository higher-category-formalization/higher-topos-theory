module

import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalMarkedRightCone
import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalMarkedSliceFiltered
import all HigherToposTheory.Chapter7.HypercoverPointedSource.StrictMarkedSourceIndex
import all HigherToposTheory.Chapter7.HypercoverPointedSource.ActualPointedSourceCone
import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.DisplayedFullComponentCocone
import all HigherToposTheory.Chapter5.CoherentPointedReindexing
import HigherToposTheory.Chapter4.CofinalUndercategories
import HigherToposTheory.Chapter4.LeftFibrationColimitCones
import HigherToposTheory.Chapter5.FilteredContractible

/-! The pointed cocone on the original marked slice has the same
colimit as the actual original source cone. -/

open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open HoyoisLocalizedComparison

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 170000

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C}
  (K : KanCat.{u}) (a : HypercoverIndex.Index (HypercoverIndex.ObjectClass.split J X))
  (v : a.obj.left ⟶ constantCoefficient K.obj)

private theorem originalSourceCone_colimit :
    IsColimitDiagram (HoyoisDegreeZero.sourceCone (J := J) (X := X) K) :=
  (spaceColimitFunctor_vertex (largeStrictDiagram (J := J) (X := X) K)).2.1

theorem sourcePointedRightCone_colimit
    (l : CoherentPointedReindexing.Lift (actualSourceCoconeBasepoint K a v)) :
    IsColimitDiagram (sourcePointedRightCone K a v l) := by
  let c := sourcePointedRightCone K a v l
  have h := (coherentMarkedSlice_filtered a).isWeaklyContractible
  apply (isColimitDiagram_iff_comp_of_isLeftFibration _
    (isLeftFibration_simplicialUndercategoryProjection _) h c).2
  rw [sourcePointedRightCone_projection]
  exact (isColimitDiagram_restrict_iff (coherentMarkedSlice_projection_cofinal a) _).1
    (originalSourceCone_colimit K)

end
end HigherToposTheory.HoyoisEquivalenceRecognition
