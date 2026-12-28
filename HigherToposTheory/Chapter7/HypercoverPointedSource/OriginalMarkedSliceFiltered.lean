module

import all HigherToposTheory.Chapter7.HypercoverPointedSource.StrictMarkedSourceIndex
import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.DisplayedFullComponentCocone
import all HigherToposTheory.Chapter7.CoherentHypercoverCofiltered
import HigherToposTheory.Chapter5.Filtered
import HigherToposTheory.Chapter5.KappaCofinalImpliesCofinal

/-! The exact pointed coherent slice is filtered by the existing
cofilteredness of the original completed hypercover nerve. -/

open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial HigherToposTheory.HypercoverExInfinity

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open HoyoisLocalizedComparison HoyoisDegreeZero

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 160000

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C} (a : HypercoverIndex.Index (HypercoverIndex.ObjectClass.split J X))

private theorem originalLargeComparisonIndex_filtered : HigherToposTheory.IsFiltered (largeComparisonIndex J X) := by
  have hBase : HigherToposTheory.IsFiltered (comparisonIndex J X) :=
    HypercoverInitiality.ambient_op_filtered (HypercoverIndex.ObjectClass.split J X)
  have hLift : HigherToposTheory.IsKappaFiltered (largeComparisonIndex J X) Cardinal.aleph0.{u+1} :=
    (HigherToposTheory.isKappaFiltered_iff_shared _ _).2
      ((LeanFormalizations.Quasicategories.isKappaFiltered_ulift_iff _ _).2
        ((HigherToposTheory.isKappaFiltered_iff_shared _ Cardinal.aleph0.{u+1}).1 hBase))
  change HigherToposTheory.IsKappaFiltered _ Cardinal.aleph0.{u+2}
  simpa only [Cardinal.lift_aleph0] using
    (HigherToposTheory.isKappaFiltered_lift_iff.{u+2,u+1,u+2} (largeComparisonIndex J X) Cardinal.aleph0.{u+1}).2 hLift

private theorem originalMarkedPoint_finite :
    HasCardinalLT (Δ[0] : SSet.{u+2}).N Cardinal.aleph0.{u+2} :=
  (LeanFormalizations.Quasicategories.isKappaSmall_aleph0_iff (Δ[0] : SSet.{u+2})).2 inferInstance

theorem coherentMarkedSlice_filtered : HigherToposTheory.IsFiltered (coherentMarkedSlice a) :=
  (originalLargeComparisonIndex_filtered (J := J) (X := X)).simplicialUndercategory
    originalMarkedPoint_finite (SSet.const (originalLiftedStage a))

/-- The actual marked slice projects cofinally to the original large
completed comparison index. -/
theorem coherentMarkedSlice_projection_cofinal :
    IsCofinal (simplicialUndercategoryProjection
      (SSet.const (originalLiftedStage a) : (Δ[0] : SSet.{u+2}) ⟶ largeComparisonIndex J X)) := by
  let h := originalLargeComparisonIndex_filtered (J := J) (X := X)
  obtain ⟨hSlice, hπ⟩ := h.undercategoryProjection_kappaCofinal originalMarkedPoint_finite
    (SSet.const (originalLiftedStage a))
  exact hπ.isCofinal Cardinal.isRegular_aleph0 hSlice h

end
end HigherToposTheory.HoyoisEquivalenceRecognition
