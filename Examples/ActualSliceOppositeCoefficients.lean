module

import HigherToposTheory.Chapter7.ToposShape.ActualSliceOppositeCoefficients
import all Examples.CofilteredSliceConeComparison

open CategoryTheory Opposite SSet
open HigherToposTheory HigherToposTheory.EtaleSliceFibration HigherToposTheory.ToposShape
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace Examples.ActualSliceOppositeCoefficients

/-- The coefficient comparison restricts to the actual point-to-two-point
inclusion in the original certified slice classifier. -/
theorem exists_actualSliceOppositeCoefficients_finiteInclusion :
    ∃ ψ : sliceClassifierSpaces.{0}.op ⟶ (LTop.{0} : SSet.{2}),
      ClassifiesCartesianFibration (targetEval spaces.{0})
        (oppositeOfClassifier (ψ ≫ LTop.{0}.ι)) ∧
      let B := sliceClassifierSpaces.{0}
      let U := SSet.uliftFunctor.{2, 1}
      let a : (Δ[1] : SSet.{2}) ⟶ B := (uliftStdIso.{1, 2} ⦋1⦌).inv ≫
        U.map (SSet.yonedaEquiv.symm Examples.CofilteredSliceConeComparison.finiteInclusion.edge)
      let b := a ≫ actualSliceOppositeBase ψ
      let χ := b ≫ SSet.opFunctor.map LTop.{0}.ι
      let K := U.obj spaces.{0}.op
      RightFibrationZigzag
        (Over.mk (MarkedSSet.coefficientProjection B (cartesianClassifierPullback χ)))
        ((Over.pullback b).obj
          (Over.mk (MarkedSSet.coefficientProjection K lTopMarkedFibration.{0}))) := by
  obtain ⟨ψ, hψ⟩ := exists_spacesSliceLTopClassifier.{0}
  refine ⟨ψ, hψ, ?_⟩
  intro B U a b χ K
  exact rightFibrationZigzag_actualSliceOppositeSpacesCoefficients ψ a

end Examples.ActualSliceOppositeCoefficients
