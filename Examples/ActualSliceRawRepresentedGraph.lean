module

import HigherToposTheory.Chapter7.ToposShape.ActualSliceRawRepresentedGraph
import all Examples.CofilteredSliceConeComparison
import all HigherToposTheory.Chapter6.ColimitTransformations
import HigherToposTheory.Chapter3.MarkedLimits
import all HigherToposTheory.Chapter2.RightFibrationPointwiseEquivalences

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory HigherToposTheory.EtaleSliceFibration HigherToposTheory.ToposShape
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace Examples.ActualSliceRawRepresentedGraph

set_option maxHeartbeats 1100000 in
set_option backward.isDefEq.respectTransparency false in
/-- Over the literal point-to-two-point edge, the actual marked graph and
the raw represented evaluation compare by a homotopy over the space base. -/
theorem exists_rawRepresentedGraphComparison_finiteInclusion :
    ∃ ψ : sliceClassifierSpaces.{0}.op ⟶ (LTop.{0} : SSet.{2}),
      ClassifiesCartesianFibration (targetEval spaces.{0}) (oppositeOfClassifier (ψ ≫ LTop.{0}.ι)) ∧
      let C := spaces.{0}
      let I := (Δ[1] : SSet.{1})
      let E := (ihom I).obj C
      let f : I ⟶ C := SSet.yonedaEquiv.symm Examples.CofilteredSliceConeComparison.finiteInclusion.edge
      let K := f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)
      let P := fixedTargetArrowFiber (SSet.const K : (Δ[0] : SSet.{1}) ⟶ C)
      let i : P ⟶ E := pullback.fst _ _
      let a := arrowEndpoint C 0
      let U := SSet.uliftFunctor.{2, 1}
      let B := sliceClassifierSpaces.{0}
      let S := Over.mk (U.map (i ≫ a))
      let χ := actualSliceRawClassifierDiagram ψ
      let D := actualSliceRawClassifierCoefficient ψ K
      let Z := cartesianClassifierPullback χ
      let b := actualSliceOppositeBase ψ
      let k : B _⦋0⦌ := ULift.up K
      let Q := (Over.pullback b).obj (Over.mk (simplicialOvercategoryProjection
        ((SSet.const k : (Δ[0] : SSet.{2}) ⟶ B) ≫ b)))
      let G := MarkedSSet.diagramParameter ((MarkedSSet.sharpOver B).obj S) (MarkedSSet.flat.obj (U.obj I))
      ∃ (d : Over.mk (U.map f) ⟶ S) (m : S ⟶ Q) (g : G ⟶ Z) (e : U.obj I ⟶ catInfinity.lift D),
        SimplicialHomotopicOver (actualSliceStrictSourceComparison K ≫ m) (actualSliceClassifierSliceMap ψ K) ∧
        SimplicialHomotopicOver
          (d ≫ m ≫ actualSliceClassifierForgetToRawCoefficient ψ K ≫
            classifierCoefficientComparisonOver χ D ≫ coefficientProjectionPre e Z)
          (d ≫ actualSliceMarkedGraphTranspose (U.obj I) S Z g) := by
  obtain ⟨ψ, hψ⟩ := exists_spacesSliceLTopClassifier.{0}
  refine ⟨ψ, hψ, ?_⟩
  intro C I E f K P i a U B S χ D Z b k Q G
  let d₀ := curry (intervalMax ≫ f)
  have hd₁ : d₀ ≫ arrowEndpoint C 1 = SSet.const K := by
    change curry (intervalMax ≫ f) ≫ arrowEndpoint C 1 = _
    rw [curry_arrowEndpoint, leftCylinderEndpoint, ← Category.assoc,
      ColimitTransformation.lift_const_one_intervalMax, SSet.const_comp]
  let d : I ⟶ P := pullback.lift d₀ (stdSimplex.isTerminalObj₀.from I) (by rw [hd₁, SSet.comp_const])
  have hd₀ : d ≫ i ≫ a = f := by
    rw [← Category.assoc, show d ≫ i = d₀ from pullback.lift_fst _ _ _]
    change curry (intervalMax ≫ f) ≫ arrowEndpoint C 0 = _
    rw [curry_arrowEndpoint, leftCylinderEndpoint, ← Category.assoc,
      ColimitTransformation.lift_const_zero_intervalMax, Category.id_comp]
  obtain ⟨_, _, t, _, _, _, _, _, _, _, ht, _, h₀, h₁⟩ := exists_actualSliceGraphSections.{0}
  let δ : Over.mk (U.map f) ⟶ S := Over.homMk (U.map d) (by
    change U.map d ≫ U.map (i ≫ a) = U.map f
    rw [← Functor.map_comp, hd₀])
  obtain ⟨m, _, g, e, hm, _, _, _, _, _, h⟩ :=
    exists_actualSliceMarkedGraph_homotopicOver_rawClassifierEvaluation hψ K (stdSimplex.δ 2 ≫ t) ht h₀ (h₁ K)
  refine ⟨δ, m, g, e, hm, ?_⟩
  simpa only [Category.assoc, Category.comp_id] using homotopicOver_whisker δ (𝟙 _) h

end Examples.ActualSliceRawRepresentedGraph
