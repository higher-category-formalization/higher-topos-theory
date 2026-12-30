module

import HigherToposTheory.Chapter7.ToposShape.ActualSliceRepresentableComparison
import all Examples.CofilteredSliceConeComparison

open CategoryTheory Limits Opposite SSet
open HigherToposTheory HigherToposTheory.EtaleSliceFibration HigherToposTheory.ToposShape
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace Examples.ActualSliceRepresentableComparison

/-- On the moving finite inclusion, the representable right fibration of the
actual classified target has the fixed-coefficient universal-section model. -/
theorem rightFibrationZigzag_actualSliceClassifiedVertex_finiteInclusion :
    ∃ ψ : sliceClassifierSpaces.{0}.op ⟶ (LTop.{0} : SSet.{2}),
      ClassifiesCartesianFibration (targetEval spaces.{0})
        (oppositeOfClassifier (ψ ≫ LTop.{0}.ι)) ∧
      let U := SSet.uliftFunctor.{2, 1}
      let B := sliceClassifierSpaces.{0}
      let b := actualSliceOppositeBase ψ
      let K := spaces.ofKan (discreteKan (Fin 2))
      let a : (Δ[1] : SSet.{2}) ⟶ B := (uliftStdIso.{1, 2} ⦋1⦌).inv ≫
        U.map (SSet.yonedaEquiv.symm Examples.CofilteredSliceConeComparison.finiteInclusion.edge)
      let x := b.app (op ⦋0⦌) (ULift.up K)
      RightFibrationZigzag
        ((Over.pullback a).obj ((Over.pullback b).obj (Over.mk (simplicialOvercategoryProjection
          (SSet.const x : (Δ[0] : SSet.{2}) ⟶ (LTop.{0} : SSet.{2}).op)))))
        ((Over.pullback a).obj ((Over.pullback b).obj
          (Over.mk (pullback.snd lTopOverInitialProj.{0} (lTopCartesianSpaceSection K))))) := by
  obtain ⟨ψ, hψ⟩ := exists_spacesSliceLTopClassifier.{0}
  refine ⟨ψ, hψ, ?_⟩
  intro U B b K a x
  exact (rightFibrationZigzag_actualSliceClassifiedVertex_to_universalSections hψ K).baseChange a

end Examples.ActualSliceRepresentableComparison
