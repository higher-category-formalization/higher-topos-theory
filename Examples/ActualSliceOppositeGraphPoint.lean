module

import HigherToposTheory.Chapter7.ToposShape.ActualSliceOppositeGraphPoint
import all Examples.ActualSliceRawRepresentedGraph
import all Examples.CofilteredSliceConeComparison
import all HigherToposTheory.Chapter6.ColimitTransformations
import HigherToposTheory.Chapter3.MarkedLimits
import all HigherToposTheory.Chapter2.RightFibrationPointwiseEquivalences

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory HigherToposTheory.EtaleSliceFibration HigherToposTheory.ToposShape
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace Examples.ActualSliceOppositeGraphPoint

set_option maxHeartbeats 1250000 in
set_option backward.isDefEq.respectTransparency false in
/-- The chosen precomposition for the literal point-to-two-point graph also
compares to that graph after taking opposites in its strict source fiber. -/
theorem exists_oppositeGraphPointComparison_finiteInclusion :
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
      let T := Over.mk (U.map f)
      let x : T.left _⦋0⦌ := ULift.up (stdSimplex.obj₀Equiv.symm 0)
      let p₀ : (Δ[0] : SSet.{2}) ⟶ B := SSet.const (T.hom.app (op ⦋0⦌) x)
      ∃ (d : T ⟶ S) (m : S ⟶ Q) (g : G ⟶ Z) (e : U.obj I ⟶ catInfinity.lift D),
        let r := d ≫ m ≫ actualSliceClassifierForgetToRawCoefficient ψ K ≫ classifierCoefficientComparisonOver χ D
        let n := d ≫ actualSliceMarkedGraphTranspose (U.obj I) S Z g
        let hZ := cartesianClassifierPullback_rlp χ
        let xr := r.left.app (op ⦋0⦌) x
        let xn := n.left.app (op ⦋0⦌) x
        ∃ (hr : (SSet.const ((MarkedSSet.coefficientProjection (catInfinity.lift D) Z).app (op ⦋0⦌) xr) :
            (Δ[0] : SSet.{2}) ⟶ B) = p₀)
          (hn : (SSet.const ((MarkedSSet.coefficientProjection (U.obj I) Z).app (op ⦋0⦌) xn) :
            (Δ[0] : SSet.{2}) ⟶ B) = p₀),
          let F := coefficientVertexFunctor hZ xr ≫ (pullback.congrHom (rfl : Z.hom.hom = Z.hom.hom) hr).hom
          let α := coefficientVertexFunctor hZ xn ≫ (pullback.congrHom (rfl : Z.hom.hom = Z.hom.hom) hn).hom
          AreHomotopic (SSet.opFunctor.map e ≫ SSet.opFunctor.map F) (SSet.opFunctor.map α) := by
  obtain ⟨ψ, hψ, h⟩ := Examples.ActualSliceRawRepresentedGraph.exists_rawRepresentedGraphComparison_finiteInclusion
  refine ⟨ψ, hψ, ?_⟩
  intro C I E f K P i a U B S χ D Z b k Q G T x p₀
  obtain ⟨d, m, g, e, _, hMatch⟩ := h
  let r : T ⟶ Over.mk (MarkedSSet.coefficientProjection (catInfinity.lift D) Z) :=
    d ≫ m ≫ actualSliceClassifierForgetToRawCoefficient ψ K ≫ classifierCoefficientComparisonOver χ D
  let n : T ⟶ Over.mk (MarkedSSet.coefficientProjection (U.obj I) Z) :=
    d ≫ actualSliceMarkedGraphTranspose (U.obj I) S Z g
  have hBase {A : SSet.{2}} (s : T ⟶ Over.mk (MarkedSSet.coefficientProjection A Z)) :
      (SSet.const ((MarkedSSet.coefficientProjection A Z).app (op ⦋0⦌) (s.left.app (op ⦋0⦌) x)) :
        (Δ[0] : SSet.{2}) ⟶ B) = p₀ := by
    have hW : s.left ≫ MarkedSSet.coefficientProjection A Z = T.hom := s.w
    exact congrArg SSet.const (congrArg (fun h : T.left ⟶ B ↦ h.app (op ⦋0⦌) x) hW)
  let hr := hBase r
  let hn := hBase n
  let hZ := cartesianClassifierPullback_rlp χ
  let α := coefficientVertexFunctor hZ (n.left.app (op ⦋0⦌) x) ≫
    (pullback.congrHom (rfl : Z.hom.hom = Z.hom.hom) hn).hom
  have hM : SimplicialHomotopicOver (r ≫ coefficientProjectionPre e Z) n := by
    simpa only [r, n, Category.assoc] using hMatch
  exact ⟨d, m, g, e, hr, hn, areHomotopic_oppositeCoefficientVertexFunctor_pre_of_homotopicOver
    hZ x r n e hM p₀ (SSet.const_comp _ _) hr hn α (AreHomotopic.refl _)⟩

end Examples.ActualSliceOppositeGraphPoint
