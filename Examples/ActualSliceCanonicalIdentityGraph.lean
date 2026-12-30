module

import HigherToposTheory.Chapter7.ToposShape.ActualSliceCanonicalIdentityGraph
import HigherToposTheory.Chapter3.MarkedLimits

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory HigherToposTheory.EtaleSliceFibration HigherToposTheory.ToposShape
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace Examples.ActualSliceCanonicalIdentityGraph

set_option maxHeartbeats 1050000 in
set_option backward.isDefEq.respectTransparency false in
/-- At the discrete two-point space, the marked actual identity graph
and the canonical slice unit in the same coefficient chart are homotopic. -/
theorem exists_markedCanonicalIdentityGraph_twoPoint :
    ∃ ψ : sliceClassifierSpaces.{0}.op ⟶ (LTop.{0} : SSet.{2}),
      ClassifiesCartesianFibration (targetEval spaces.{0}) (oppositeOfClassifier (ψ ≫ LTop.{0}.ι)) ∧
      let C := spaces.{0}
      let K := spaces.ofKan (discreteKan (Fin 2))
      let I := (Δ[1] : SSet.{1})
      let A := (Δ[0] : SSet.{1})
      let E := (ihom I).obj C
      let a := arrowEndpoint C 0
      let P := fixedTargetArrowFiber (SSet.const K : A ⟶ C)
      let i : P ⟶ E := pullback.fst _ _
      let q := overcategoryToFixedTargetArrowFiber (SSet.const K : A ⟶ C)
      let x := q.app (op ⦋0⦌) (overcategoryVertex (Edge.id K))
      let U := SSet.uliftFunctor.{2, 1}
      let B := sliceClassifierSpaces.{0}
      let χ := actualSliceRawClassifierDiagram ψ
      let Z := cartesianClassifierPullback χ
      let S := Over.mk (U.map (i ≫ a))
      let G := MarkedSSet.diagramParameter ((MarkedSSet.sharpOver B).obj S) (MarkedSSet.flat.obj (U.obj I))
      ∃ (c : U.obj E ⟶ Z.left.obj) (g : G ⟶ Z),
        let n := actualSliceMarkedGraphTranspose (U.obj I) S Z g
        let w := n.left.app (op ⦋0⦌) (ULift.up x)
        let s : (Δ[0] : SSet.{2}) ⟶ B :=
          SSet.const ((MarkedSSet.coefficientProjection (U.obj I) Z).app (op ⦋0⦌) w)
        ∃ (b : s = SSet.const (ULift.up K)) (e : U.obj P ⟶ pullback Z.hom.hom (SSet.const (ULift.up K))),
          e ≫ pullback.fst _ _ = U.map i ≫ c ∧
          AreHomotopic (coefficientVertexFunctor (cartesianClassifierPullback_rlp χ) w ≫
            (pullback.congrHom rfl b).hom)
            (U.map (SSet.yonedaEquiv.symm ((actualSliceCanonicalUnitEdge K).map q).edge) ≫ e) := by
  obtain ⟨ψ, hψ⟩ := exists_spacesSliceLTopClassifier.{0}
  refine ⟨ψ, hψ, ?_⟩
  intro C K I A E a P i q x U B χ Z S G
  obtain ⟨j, l, _, hj, hJ, hEnd, hl, hCL, hCart, _, _, _⟩ :=
    exists_coherentActualSliceCoefficientSection.{0}
  obtain ⟨t, ht₀, _, hInput, ht, hStart, h₀, h₁⟩ :=
    exists_actualSliceGraphTriangle.{0} j l hj hJ hEnd hl hCL hCart
  obtain ⟨d, _, hD, _, _, hHom⟩ :=
    exists_actualSliceIdentityGraph_comparesCanonicalUnit K j l hj hJ hEnd hl hCL t ht₀ ht hStart hInput
  obtain ⟨c, g, hc, _, _, hg, _⟩ :=
    exists_markedGraphOfCertifiedActualSlice hψ K (stdSimplex.δ 2 ≫ t) ht h₀ (h₁ K)
  obtain ⟨z, _, hz, _, _, _⟩ := exists_actualSliceIdentityContraction K
  have hx : (SSet.const x : A ⟶ P) ≫ i = SSet.const K ≫ curry (snd I C) := by
    have hEq : x = z := overcategoryToFixedTargetArrowFiber_identity K z hz
    rw [hEq, hz]
  exact ⟨c, g, exists_actualSliceMarkedGraphIdentity_compatibleWithCanonicalUnit
    (cartesianClassifierPullback_rlp χ) K (stdSimplex.δ 2 ≫ t) c g hc hg hx d hD hHom⟩

end Examples.ActualSliceCanonicalIdentityGraph
