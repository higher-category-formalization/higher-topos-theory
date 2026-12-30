module

import HigherToposTheory.Chapter7.ToposShape.ActualSliceOppositeFixedCoefficient
import all Examples.CofilteredSliceConeComparison

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory Opposite SSet
open HigherToposTheory HigherToposTheory.EtaleSliceFibration HigherToposTheory.ToposShape
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace Examples.ActualSliceOppositeFixedCoefficient

/-- Along the actual point-to-two-point inclusion, the unmarked evaluation at
the fixed two-point coefficient carries the established slice comparison. -/
theorem exists_chosenSliceOppositeCoefficientFixedSlice_finiteInclusion :
    ∃ ψ : sliceClassifierSpaces.{0}.op ⟶ (LTop.{0} : SSet.{2}),
      ClassifiesCartesianFibration (targetEval spaces.{0})
        (oppositeOfClassifier (ψ ≫ LTop.{0}.ι)) ∧
      let T : SSet.{2} := Δ[1]
      let U := SSet.uliftFunctor.{2, 1}
      let d : T ⟶ sliceClassifierSpaces.{0} := (uliftStdIso.{1, 2} ⦋1⦌).inv ≫
        U.map (SSet.yonedaEquiv.symm Examples.CofilteredSliceConeComparison.finiteInclusion.edge)
      let k := spaces.ofKan (discreteKan (Fin 2))
      let b := d ≫ actualSliceOppositeBase ψ
      let i := lift (𝟙 T) (SSet.const (ULift.up (opObjEquiv.symm k)))
      let evaluation := (actualSliceOppositeCoefficientFamily d
        (chosenSliceOppositeSpacesCoefficient (ψ := ψ) d)).left.hom
      RightFibrationZigzag
        ((Over.pullback b).obj (Over.mk (simplicialOvercategoryProjection
          (SSet.const (lTopOpVertex (spaceSliceTopos k) (isInfinityTopos_spaceSliceTopos k)) :
            (Δ[0] : SSet.{2}) ⟶ (LTop.{0} : SSet.{2}).op))))
        ((Over.pullback i).obj (Over.mk (pullback.snd lTopOverInitialProj.{0} evaluation))) := by
  obtain ⟨ψ, hψ⟩ := exists_spacesSliceLTopClassifier.{0}
  refine ⟨ψ, hψ, ?_⟩
  intro T U d k b i evaluation
  exact rightFibrationZigzag_chosenSliceOppositeCoefficientFixedSlice (ψ := ψ) d k

end Examples.ActualSliceOppositeFixedCoefficient
