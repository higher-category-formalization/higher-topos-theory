module

import HigherToposTheory.Chapter7.ToposShape.ActualSliceOppositeInverseImage
import all HigherToposTheory.Chapter7.ToposShape.ActualSliceCompatibleOppositeCoefficientEvaluation
import all HigherToposTheory.Chapter7.ToposShape.ActualSliceOppositeIdentityEvaluation
import HigherToposTheory.Chapter7.ToposShape.ActualSliceCanonicalIdentityGraph

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory HigherToposTheory.EtaleSliceFibration HigherToposTheory.ToposShape
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace Examples.ActualSliceCompatibleOppositeTwoPoint

set_option maxHeartbeats 1450000 in
set_option backward.isDefEq.respectTransparency false in
/-- The same certified actual graph and the opposite represented
evaluation agree with the canonical slice unit at the two-point
identity, in compatible strict coefficient charts. The same triangle
and chart supply the raw coefficient for opposite transport. -/
theorem exists_actualSliceCompatibleOppositeEvaluation_twoPoint :
    ∃ ψ : sliceClassifierSpaces.{0}.op ⟶ (LTop.{0} : SSet.{2}),
      ClassifiesCartesianFibration (targetEval spaces.{0}) (oppositeOfClassifier (ψ ≫ LTop.{0}.ι)) ∧
      let K := spaces.ofKan (discreteKan (Fin 2))
      let C := spaces.{0}
      let I := (Δ[1] : SSet.{1})
      let A := (Δ[0] : SSet.{1})
      let E := (ihom I).obj C
      let a := arrowEndpoint C 0
      let U := SSet.uliftFunctor.{2, 1}
      let B := sliceClassifierSpaces.{0}
      let P := fixedTargetArrowFiber (SSet.const K : A ⟶ C)
      let i : P ⟶ E := pullback.fst _ _
      let q := overcategoryToFixedTargetArrowFiber (SSet.const K : A ⟶ C)
      let x : P _⦋0⦌ := q.app (op ⦋0⦌) (overcategoryVertex (Edge.id K))
      let k : B _⦋0⦌ := ULift.up K
      let k₀ : (Δ[0] : SSet.{2}) ⟶ B := SSet.const k
      let b := actualSliceOppositeBase ψ
      let S := Over.mk (U.map (i ≫ a))
      let Q := (Over.pullback b).obj (Over.mk (simplicialOvercategoryProjection (k₀ ≫ b)))
      let χ := actualSliceRawClassifierDiagram ψ
      let D := actualSliceRawClassifierCoefficient ψ K
      let χ' := χ ≫ classifierOppositeMap
      let Z := cartesianClassifierPullback χ
      let Z' := cartesianClassifierPullback χ'
      let G := MarkedSSet.diagramParameter ((MarkedSSet.sharpOver B).obj S) (MarkedSSet.flat.obj (U.obj I))
      let W := pullback Z.hom.hom k₀
      let W' := pullback Z'.hom.hom k₀
      ∃ (m : S ⟶ Q) (c : U.obj E ⟶ Z.left.obj) (g : G ⟶ Z) (e : U.obj I ⟶ catInfinity.lift D)
        (d₀ : U.obj P ⟶ W)
        (r : (catInfinity.lift D).op ⟶ catInfinity.lift (oppositeCoefficient D)) (J : W.op ⟶ W'),
        let M := m ≫ actualSliceClassifierForgetToRawCoefficient ψ K
        let N := actualSliceMarkedGraphTranspose (U.obj I) S Z g
        let f := M ≫ classifierCoefficientComparisonOver χ D
        let f' := M ≫ classifierCoefficientOppositeMap χ D ≫
          classifierCoefficientComparisonOver χ' (oppositeCoefficient D)
        let x' : (U.obj P) _⦋0⦌ := ULift.up x
        let α := U.map (SSet.yonedaEquiv.symm ((actualSliceCanonicalUnitEdge K).map q).edge) ≫ d₀
        SimplicialHomotopicOver (f ≫ coefficientProjectionPre e Z) N ∧ d₀ ≫ pullback.fst Z.hom.hom k₀ = U.map i ≫ c ∧
        c ≫ Z.hom.hom = U.map (targetEval C) ∧ categoricalEquivalences c ∧
        (∀ a : (Δ[1] : SSet.{2}) ⟶ U.obj E,
          HigherToposTheory.IsCartesianEdge (U.map (targetEval C)) a →
            HigherToposTheory.IsCartesianEdge Z.hom.hom (a ≫ c)) ∧
        ∃ hF' : (SSet.const ((MarkedSSet.coefficientProjection (catInfinity.lift (oppositeCoefficient D)) Z').app
            (op ⦋0⦌) (f'.left.app (op ⦋0⦌) x')) : (Δ[0] : SSet.{2}) ⟶ B) = k₀,
          let F' : catInfinity.lift (oppositeCoefficient D) ⟶ W' :=
            coefficientVertexFunctor (cartesianClassifierPullback_rlp χ') (f'.left.app (op ⦋0⦌) x') ≫
              (pullback.congrHom (rfl : Z'.hom.hom = Z'.hom.hom) hF').hom
          categoricalEquivalences F' ∧ categoricalEquivalences r ∧ categoricalEquivalences J ∧
            AreHomotopic (SSet.opFunctor.map e ≫ r ≫ F') (SSet.opFunctor.map α ≫ J) ∧
            let z := N.left.app (op ⦋0⦌) x'
            ∃ hg : (SSet.const ((MarkedSSet.coefficientProjection (U.obj I) Z).app (op ⦋0⦌) z) :
                (Δ[0] : SSet.{2}) ⟶ B) = k₀,
            AreHomotopic (coefficientVertexFunctor (cartesianClassifierPullback_rlp χ) z ≫
              (pullback.congrHom rfl hg).hom) α ∧
            ∃ (l : I ⟶ (ihom (C ⊗ C)).obj E) (τ : (Δ[2] : SSet.{1}) ⟶ (ihom E).obj E)
              (A : MarkedSSet.diagramParameter ((MarkedSSet.sharpOver B).obj (Over.mk (𝟙 B)))
                (MarkedSSet.flat.obj B) ⟶ Z),
              stdSimplex.δ 0 ≫ τ = l ≫ (pre (lift a (targetEval C))).app E ∧
              g.left.hom = (Functor.Monoidal.μIso U P I).hom ≫
                U.map ((i ▷ I) ≫ uncurry (stdSimplex.δ 2 ≫ τ)) ≫ c ∧
              A.left.hom = (Functor.Monoidal.μIso U C C).hom ≫ U.map (SSet.ι₀ ≫ uncurry l) ≫ c ∧
              HasActualSliceOppositeInverseImageCoefficientTransport ψ
                (actualSliceRawCoefficientMarkedSection Z A) := by
  obtain ⟨ψ, hψ⟩ := exists_spacesSliceLTopClassifier.{0}
  refine ⟨ψ, hψ, ?_⟩
  intro K C I A E a U B P i q x k k₀ b S Q χ D χ' Z Z' G W W'
  obtain ⟨j, l, _, hj, hjEnd, hEnd, hl, hCL, hCart, _, _, _⟩ :=
    exists_coherentActualSliceCoefficientSection.{0}
  obtain ⟨t, ht₀, _, hInput, ht, hStart, h₀, h₁⟩ :=
    exists_actualSliceGraphTriangle.{0} j l hj hjEnd hEnd hl hCL hCart
  obtain ⟨m, c, g, e, _, hmv, hc, hcEq, hcCart, hg, hMatch⟩ :=
    exists_actualSliceMarkedGraph_homotopicOver_rawClassifierEvaluation hψ K (stdSimplex.δ 2 ≫ t) ht h₀ (h₁ K)
  obtain ⟨d, _, hD, _, _, hHom⟩ :=
    exists_actualSliceIdentityGraph_comparesCanonicalUnit K j l hj hjEnd hEnd hl hCL t ht₀ ht hStart hInput
  have hx : (SSet.const x : A ⟶ P) ≫ i = SSet.const K ≫ curry (snd I C) :=
    (actualSliceStrictIdentity_mapped_from_join_and_lift K).1
  let hZ := cartesianClassifierPullback_rlp χ
  obtain ⟨hG, d₀, hProj, hCan⟩ := exists_actualSliceMarkedGraphIdentity_compatibleWithCanonicalUnit
    hZ K (stdSimplex.δ 2 ≫ t) c g hc hg hx d hD hHom
  let M : S ⟶ classifierCoefficientOver χ D := m ≫ actualSliceClassifierForgetToRawCoefficient ψ K
  let N : S ⟶ Over.mk (MarkedSSet.coefficientProjection (U.obj I) Z) := actualSliceMarkedGraphTranspose (U.obj I) S Z g
  let x' : S.left _⦋0⦌ := ULift.up x
  let α : U.obj I ⟶ W := U.map (SSet.yonedaEquiv.symm ((actualSliceCanonicalUnitEdge K).map q).edge) ≫ d₀
  have hId := actualSliceClassifierFactor_rawIdentity ψ K m hmv
  have hxK : (i ≫ a).app (op ⦋0⦌) x = K := by
    change (q ≫ i ≫ a).app (op ⦋0⦌) (overcategoryVertex (Edge.id K)) = K
    rw [overcategoryToFixedTargetArrowFiber_source]
    exact simplicialOvercategoryProjection_overcategoryVertex _
  have hp : (SSet.const x' : (Δ[0] : SSet.{2}) ⟶ S.left) ≫ S.hom = k₀ :=
    (SSet.const_comp _ _).trans (congrArg SSet.const (congrArg ULift.up hxK))
  have hM : SimplicialHomotopicOver
      ((M ≫ classifierCoefficientComparisonOver χ D) ≫ coefficientProjectionPre e Z) N := by
    simpa only [M, N, Category.assoc] using hMatch
  let R := M ≫ classifierCoefficientComparisonOver χ D
  let R' := M ≫ classifierCoefficientOppositeMap χ D ≫
    classifierCoefficientComparisonOver χ' (oppositeCoefficient D)
  let hR := coefficientSection_basePoint_eq x' R k₀ hp
  let hR' := coefficientSection_basePoint_eq x' R' k₀ hp
  obtain ⟨r, J, _, hF', hr, hJ, _, h⟩ := exists_compatible_oppositeClassifierCoefficientEvaluation
    χ D x' M N e hId hM k₀ hp hR hR' hG α hCan
  let A₀ := actualSliceRawCoefficientMarkedFamily hZ c hc hcCart j l hj hl hCart
  have hA := actualSliceRawCoefficientMarkedFamily_left_hom hZ c hc hcCart j l hj hl hCart
  refine ⟨m, c, g, e, d₀, r, J, hM, hProj, hc, hcEq, hcCart, hR', hF', hr, hJ, h, hG, hCan,
    l, t, A₀, ht₀, hg, hA, exists_actualSliceOppositeInverseImageCoefficient_transport ψ _ ?_⟩
  dsimp only
  rintro ⟨L⟩
  exact inverseImage_actualSliceRawCoefficientMarkedSection hZ c hc hcCart
    (.of_categoricalEquivalences _ hcEq) j l hj hjEnd hEnd hl hCL A₀ hA L

end Examples.ActualSliceCompatibleOppositeTwoPoint
