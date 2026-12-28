module

import HigherToposTheory.Chapter7.ToposShape.ActualSliceCoefficientSection
import all Examples.CofilteredSliceConeComparison

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory Opposite SSet
open HigherToposTheory HigherToposTheory.EtaleSliceFibration HigherToposTheory.ToposShape
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod

namespace Examples.ActualSliceCoefficientSection

/-- The actual point-to-two-point inclusion induces Cartesian pullback in the
certified slice classifier, with the two-point coefficient held fixed. -/
theorem exists_classifiedActualSliceCoefficient_finiteInclusion
    {ψ : sliceClassifierSpaces.{0}.op ⟶ (LTop.{0} : SSet.{2})}
    (hψ : ClassifiesCartesianFibration (targetEval spaces.{0})
      (oppositeOfClassifier (ψ ≫ LTop.{0}.ι))) :
    let C := spaces.{0}
    let U := SSet.uliftFunctor.{2, 1}
    let χ := oppositeOfClassifier (ψ ≫ LTop.{0}.ι)
    let q := pullback.snd ambientUniversalProjection.{1}.hom χ
    let a := SSet.yonedaEquiv.symm Examples.CofilteredSliceConeComparison.finiteInclusion.edge
    let k := spaces.ofKan (discreteKan (Fin 2))
    ∃ f : U.obj (C ⊗ C) ⟶ pullback ambientUniversalProjection.{1}.hom χ,
      f ≫ q = U.map (fst C C) ∧
      HigherToposTheory.IsCartesianEdge q ((uliftStdIso.{1, 2} ⦋1⦌).inv ≫
        U.map (lift a (SSet.const k)) ≫ f) := by
  intro C U χ q a k
  obtain ⟨f, hf, hcart⟩ := exists_classifiedActualSliceCoefficient hψ
  exact ⟨f, hf, hcart k a⟩

end Examples.ActualSliceCoefficientSection
