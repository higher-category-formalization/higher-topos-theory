module

import HigherToposTheory.Chapter7.ToposShape.ActualSliceClassifierFinality
import HigherToposTheory.Chapter7.ToposShape.ActualSliceOppositeRepresentedClassifierTransport
import all Examples.ActualSliceRawRepresentedGraph
import all Examples.CofilteredSliceConeComparison

open CategoryTheory Limits Opposite SSet
open HigherToposTheory HigherToposTheory.EtaleSliceFibration HigherToposTheory.ToposShape
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace Examples.ActualSliceOppositeRepresentedClassifierTransport

set_option maxHeartbeats 750000 in
set_option backward.isDefEq.respectTransparency false in
/-- On the literal point-to-two-point inclusion, the represented classifier
transports to the restricted marked coefficient with its exact opposite
arrow coordinate and one comparison over the moving base. The same transport
takes the two-point identity to a final object with categorical-equivalence evaluation. -/
theorem exists_actualSliceOppositeRepresentedClassifierTransport_finiteInclusion :
    ∃ ψ : sliceClassifierSpaces.{0}.op ⟶ (LTop.{0} : SSet.{2}),
      ClassifiesCartesianFibration (targetEval spaces.{0}) (oppositeOfClassifier (ψ ≫ LTop.{0}.ι)) ∧
      let B := sliceClassifierSpaces.{0}
      let S := (LTop.{0} : SSet.{2}).op
      let U := SSet.uliftFunctor.{2, 1}
      let a := SSet.yonedaEquiv.symm Examples.CofilteredSliceConeComparison.finiteInclusion.edge
      let T := Over.mk (U.map a)
      let K := a.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)
      let b := actualSliceOppositeBase ψ
      let k : B _⦋0⦌ := ULift.up K
      let d : (Δ[0] : SSet.{2}) ⟶ B := SSet.const k
      let P := (Over.pullback b).obj (Over.mk (simplicialOvercategoryProjection (d ≫ b)))
      let q := lTopOppositeClassifier.{0}
      let w := b.app (op ⦋0⦌) k
      let Q := lTopOppositeRepresentedCoefficientAt w
      let χ := actualSliceRawClassifierDiagram ψ
      let D := actualSliceRawClassifierCoefficient ψ K
      let X := D.1
      let Q' := Over.mk (MarkedSSet.coefficientProjection (U.obj X.op) lTopMarkedFibration.{0})
      let χ' := χ ≫ classifierOppositeMap
      let w' := categoricalClassifierVertex (oppositeCoefficient D)
      let p' := simplicialOvercategoryProjection (SSet.const w' : (Δ[0] : SSet.{2}) ⟶ catInfinity.{1}.op)
      let m := actualSliceClassifierForgetToRawCoefficient ψ K ≫ classifierCoefficientOppositeMap χ D
      let t := eqToHom (congrArg (fun y : (catInfinity.{1}.op) _⦋0⦌ ↦
        simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{2}) ⟶ catInfinity.{1}.op))
        (actualSliceOppositeClassifierPoint_eq ψ K))
      let π := simplicialOvercategoryProjection
        (SSet.const (q.app (op ⦋0⦌) w) : (Δ[0] : SSet.{2}) ⟶ catInfinity.{1}.op)
      ∃ (i : T ⟶ P) (f : T ⟶ (Over.pullback b).obj Q) (M : Over S)
        (g₀ : M ⟶ Q) (g₁ : M ⟶ Q') (z : T ⟶ (Over.pullback b).obj M)
        (s : P ⟶ (Over.pullback b).obj (Over.mk (lTopInverseImageCoeffProj X))),
        let u := (actualSliceClassifierSliceMap ψ K).left.app (op ⦋0⦌) (overcategoryVertex (Edge.id k))
        let v := ((s ≫ (Over.pullback b).map (lTopInverseImageCoefficientInclusion X)).left ≫
          pullback.fst Q'.hom b).app (op ⦋0⦌) u
        RightFibrationPointwiseEquivalence s ∧
        IsFinal ((Over.pullback b).obj (Over.mk (lTopInverseImageCoeffProj X))).left
          (s.left.app (op ⦋0⦌) u) ∧
        categoricalEquivalences (coefficientVertexFunctor rlp_lTopMarkedFibration.{0} v) ∧
        f.left ≫ pullback.fst Q.hom b ≫ pullback.fst π q = (i ≫ m).left ≫ pullback.fst p' χ' ≫ t ∧
        SimplicialHomotopicOver (z ≫ (Over.pullback b).map g₀) f ∧
        z ≫ (Over.pullback b).map g₁ = i ≫ s ≫
          (Over.pullback b).map (lTopInverseImageCoefficientInclusion X) := by
  obtain ⟨ψ, hψ, h⟩ := Examples.ActualSliceRawRepresentedGraph.exists_rawRepresentedGraphComparison_finiteInclusion
  refine ⟨ψ, hψ, ?_⟩
  intro B S U a T K b k d P q w Q χ D X Q' χ' w' p' m t π
  dsimp only at h
  obtain ⟨d', m', _, _, _, _⟩ := h
  let i : T ⟶ P := d' ≫ m'
  obtain ⟨f, M, g₀, g₁, z, s, hF, _, _, _, hL, hR, hs, hIdentity⟩ :=
    exists_actualSliceOppositeRepresentedClassifier_transport ψ K
  refine ⟨i, i ≫ f, M, g₀, g₁, i ≫ z, s, hs,
    isFinal_actualSliceClassifierSliceMap_markedImage hψ K s hs, hIdentity, ?_, ?_, ?_⟩
  · change (i.left ≫ f.left) ≫ pullback.fst Q.hom b ≫ pullback.fst π q =
      (i.left ≫ m.left) ≫ pullback.fst p' χ' ≫ t
    simpa only [Category.assoc] using congrArg (i.left ≫ ·) hF
  · simpa only [Category.assoc] using hL.precomp i
  · simpa only [Category.assoc] using congrArg (i ≫ ·) hR

end Examples.ActualSliceOppositeRepresentedClassifierTransport
