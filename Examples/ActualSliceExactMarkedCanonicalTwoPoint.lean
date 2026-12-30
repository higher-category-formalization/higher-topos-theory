module

import all HigherToposTheory.Chapter7.ToposShape.ActualSliceCanonicalSectionPairs
import HigherToposTheory.Chapter7.ToposShape.ActualSliceReversedGraph
import all Examples.ActualSliceCompatibleOppositeTwoPoint
import all HigherToposTheory.Chapter7.ToposShape.ActualSliceOppositeIdentityEvaluation
import HigherToposTheory.Chapter7.ToposShape.ActualSliceCanonicalIdentityGraph

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory HigherToposTheory.EtaleSliceFibration HigherToposTheory.ToposShape
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace Examples.ActualSliceExactMarkedCanonicalTwoPoint

set_option maxHeartbeats 1800000 in
set_option backward.isDefEq.respectTransparency false in
/-- The exact restricted marked transport evaluates the original graph's
coefficient arrow to the opposite of the canonical slice unit at the
two-point identity. The same chosen arrow evaluates into the initial-target
restriction on the entire represented source and compares with the pair
over the canonical section on the original strict slice. Recharting the
same marked evaluation gives a pointwise equivalence to the varying
section pairs, whose arrow matches that same marked evaluation. The entire
comparison also lifts to pairs with the fixed canonical section and
through the exact marked leg of the unmarked universal-section span.
It also lifts over the inverse-image section transported from the very
same graph triangle. Its marked arrow at the classifier identity is
the reverse of the original marked graph in the strict fiber. -/
theorem exists_actualSliceExactMarkedCanonicalChart_twoPoint :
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
      let _W' := pullback Z'.hom.hom k₀
      let X := D.1
      let ZL := lTopMarkedFibration.{0}
      let p := MarkedSSet.coefficientProjection (U.obj X.op) ZL
      let QL := (Over.pullback b).obj (Over.mk (lTopInverseImageCoeffProj X))
      let j := lTopInverseImageCoefficientInclusion X
      let u := (actualSliceClassifierSliceMap ψ K).left.app (op ⦋0⦌) (overcategoryVertex (Edge.id k))
      ∃ (m : S ⟶ Q) (c : U.obj E ⟶ Z.left.obj) (g : G ⟶ Z) (e : U.obj I ⟶ catInfinity.lift D)
        (d₀ : U.obj P ⟶ W) (s : Q ⟶ QL),
        let M := m ≫ actualSliceClassifierForgetToRawCoefficient ψ K
        let N := actualSliceMarkedGraphTranspose (U.obj I) S Z g
        let f := M ≫ classifierCoefficientComparisonOver χ D
        let α := U.map (SSet.yonedaEquiv.symm ((actualSliceCanonicalUnitEdge K).map q).edge) ≫ d₀
        let v := ((s ≫ (Over.pullback b).map j).left ≫ pullback.fst p b).app (op ⦋0⦌) u
        let F := coefficientVertexFunctor rlp_lTopMarkedFibration.{0} v
        let V := pullback ZL.hom.hom (SSet.const (X := (Δ[0] : SSet.{2})) (p.app (op ⦋0⦌) v))
        SimplicialHomotopicOver (f ≫ coefficientProjectionPre e Z) N ∧ d₀ ≫ pullback.fst Z.hom.hom k₀ = U.map i ≫ c ∧
        RightFibrationPointwiseEquivalence s ∧ categoricalEquivalences F ∧
        let L := (Over.pullback b).obj (Over.mk lTopArrowInitialProj.{0})
        let p₀ := lTopArrowInitialEvalZero.{0}.left
        let c₀ := (lTopSpaceCoeffPointSection K).left
        ∃ (J' : W.op ⟶ V) (m' : Q ⟶ L) (r₁ r₂ : S ⟶ L)
          (n : S ⟶ (Over.pullback b).obj (Over.mk (pullback.snd p₀ c₀))),
          let r := (uliftStdIso.{1, 2} ⦋1⦌).inv
          let a := opEdgeMap (r ≫ e) ≫ (HigherToposTheory.ToposShape.uliftOpIso X).inv
          categoricalEquivalences J' ∧
          AreHomotopic (SSet.opFunctor.map e ≫ (HigherToposTheory.ToposShape.uliftOpIso X).inv ≫ F) (SSet.opFunctor.map α ≫ J') ∧
          m' ≫ (Over.pullback b).map lTopInitialArrowCoefficientInclusion =
            s ≫ (Over.pullback b).map j ≫ (Over.pullback b).map (coefficientProjectionPre a ZL) ∧
          SimplicialHomotopicOver r₂ r₁ ∧ SimplicialHomotopicOver r₁ (m ≫ m') ∧
          n ≫ (Over.pullback b).map (lTopCanonicalSectionPairArrow K) = r₂ ∧
          ∃ (ρ : Over.mk (lTopInverseImageCoeffProj X) ⟶
              Over.mk (lTopInverseImageCoeffProj (spaceSliceTopos K))),
            let f := s ≫ (Over.pullback b).map ρ ≫ (Over.pullback b).map (lTopSliceSectionComparison K)
            RightFibrationPointwiseEquivalence f ∧
            SimplicialHomotopicOver (m ≫ f ≫ (Over.pullback b).map (lTopSliceSectionPairArrow K)) (m ≫ m') ∧
            ∃ r : Q ⟶ (Over.pullback b).obj (Over.mk (pullback.snd p₀ c₀)),
              RightFibrationPointwiseEquivalence r ∧
              SimplicialHomotopicOver (r ≫ (Over.pullback b).map (lTopCanonicalSectionPairInclusion K)) f ∧
              SimplicialHomotopicOver (r ≫ (Over.pullback b).map (lTopCanonicalSectionPairArrow K))
                (f ≫ (Over.pullback b).map (lTopSliceSectionPairArrow K)) ∧
              let m₀ := (coefficientProjectionPost (Δ[0] : SSet.{2}) lTopOverInitialMap.{0}).left
              let T₀ := Over.mk (pullback.snd (lTopArrowFinalEvalZero.{0}.left ≫ m₀) c₀)
              let T₁ := Over.mk (pullback.snd lTopOverInitialProj.{0} (lTopCartesianSpaceSection K))
              let T₂ := Over.mk (pullback.snd lTopOverInitialProj.{0} (b ≫ lTopCartesianSpaceSection K))
              ∃ (a : T₀ ⟶ Over.mk (pullback.snd p₀ c₀)) (g : T₀ ⟶ T₁)
                (m : Q ⟶ (Over.pullback b).obj T₀) (i : (Over.pullback b).obj T₁ ≅ T₂),
                m ≫ (Over.pullback b).map a = r ∧
                RightFibrationPointwiseEquivalence (m ≫ (Over.pullback b).map g ≫ i.hom) ∧
                let π := lTopInverseImageCoeffProj spaces.{0}
                let ev := (lTopSpacesEvalAt K).left
                let V := (Over.pullback b).obj (Over.mk (pullback.snd p₀ ev ≫ π))
                ∃ (t : Over.mk (𝟙 B) ⟶ (Over.pullback b).obj (Over.mk π)) (f' : Q ⟶ V)
                  (a' : Q.left ⟶ (lTopArrowFinalOverInitialSub.{0} : SSet.{2})),
                  let s' := t ≫ (Over.pullback b).map (lTopInverseImageCoefficientInclusion C)
                  let F' := (actualSliceOppositeCoefficientFamily (ψ := ψ) (𝟙 B) s').left.hom
                  let d := lift (𝟙 B) (SSet.const (ULift.up (opObjEquiv.symm K))) ≫ F'
                  ∃ w : Q ⟶ Over.mk (pullback.snd lTopOverInitialProj.{0} d),
                    SimplicialHomotopicOver f' f ∧ RightFibrationPointwiseEquivalence w ∧
                    f'.left ≫ pullback.fst (pullback.snd p₀ ev ≫ π) b ≫ pullback.snd p₀ ev =
                      Q.hom ≫ t.left ≫ pullback.fst π b ∧
                    a' ≫ lTopArrowFinalToArrowInitial.{0}.left =
                      f'.left ≫ pullback.fst (pullback.snd p₀ ev ≫ π) b ≫ pullback.fst p₀ ev ∧
                    w.left ≫ pullback.fst lTopOverInitialProj.{0} d =
                      a' ≫ lTopArrowFinalEvalZero.{0}.left ≫
                        (coefficientProjectionPointIso lTopOverInitialMarked.{0}).hom.left ≫
                        (MarkedSSet.markedCore lTopOverInitialMarked.{0}.left).ι ∧
                    (RightFibrationPointwiseEquivalence (actualSliceClassifierSliceMap ψ K) ↔
                      IsFinal (pullback lTopOverInitialProj.{0} d) (w.left.app (op ⦋0⦌) u)) ∧
                    let z := N.left.app (op ⦋0⦌) (ULift.up x)
                    let y := (a' ≫ lTopArrowFinalToArrowInitial.{0}.left ≫
                      lTopInitialArrowCoefficientInclusion.{0}.left).app (op ⦋0⦌) u
                    let p₁ := MarkedSSet.coefficientProjection (Δ[1] : SSet.{2}) ZL
                    ∃ (hg : (SSet.const ((MarkedSSet.coefficientProjection (U.obj I) Z).app (op ⦋0⦌) z) :
                          (Δ[0] : SSet.{2}) ⟶ B) = k₀)
                      (hy : (SSet.const (p₁.app (op ⦋0⦌) y) : (Δ[0] : SSet.{2}) ⟶ _) =
                        SSet.const (p.app (op ⦋0⦌) v)),
                      let γ := coefficientVertexFunctor (cartesianClassifierPullback_rlp χ) z ≫
                        (pullback.congrHom (rfl : Z.hom.hom = Z.hom.hom) hg).hom
                      AreHomotopic (coefficientVertexFunctor rlp_lTopMarkedFibration.{0} y ≫
                        (pullback.congrHom rfl hy).hom) (opEdgeMap ((uliftStdIso.{1, 2} ⦋1⦌).inv ≫ γ) ≫ J') := by
  obtain ⟨ψ, hψ, h⟩ := Examples.ActualSliceCompatibleOppositeTwoPoint.exists_actualSliceCompatibleOppositeEvaluation_twoPoint
  refine ⟨ψ, hψ, ?_⟩
  intro K C I A E a U B P i q x k k₀ b S Q χ D χ' Z Z' G W W' X ZL p QL j u
  obtain ⟨m, c, g, e, d₀, r, J, hM, hProj, hc, hcEq, hcCart, hF', hF, hr, hJ,
    hComp, hGraph, hCan, _, _, _, _, _, _, hRaw⟩ := h
  obtain ⟨_, _, _, _, _, _, tRaw, _, _, _, _⟩ := hRaw
  obtain ⟨_, _, _, _, _, s, _, _, _, _, _, _, hs, hIdentity⟩ :=
    exists_actualSliceOppositeRepresentedClassifier_transport ψ K
  let M := m ≫ actualSliceClassifierForgetToRawCoefficient ψ K
  let f' := M ≫ classifierCoefficientOppositeMap χ D ≫ classifierCoefficientComparisonOver χ' (oppositeCoefficient D)
  let x' : (U.obj P) _⦋0⦌ := ULift.up x
  let F' : catInfinity.lift (oppositeCoefficient D) ⟶ W' :=
    coefficientVertexFunctor (cartesianClassifierPullback_rlp χ') (f'.left.app (op ⦋0⦌) x') ≫
      (pullback.congrHom (rfl : Z'.hom.hom = Z'.hom.hom) hF').hom
  let α := U.map (SSet.yonedaEquiv.symm ((actualSliceCanonicalUnitEdge K).map q).edge) ≫ d₀
  let : InnerFibration Z'.hom.hom :=
    ((MarkedSSet.rlp_markedAnodyne_toSharp_iff _ _).1 (cartesianClassifierPullback_rlp χ')).1.innerFibration
  let : W'.Quasicategory := quasicategory_of_innerFibration (pullback.snd Z'.hom.hom k₀)
  obtain ⟨J', hJ', hFinal⟩ := exists_actualSliceExactMarkedCanonicalChart ψ K e F' α r J hF hr hJ hComp s hIdentity
  let hZ := cartesianClassifierPullback_rlp χ
  have hd₀ := categoricalEquivalences_actualStrictSliceChart hZ K c hc hcCart hcEq d₀ hProj
  obtain ⟨m', r₁, r₂, n, hEval, H₂, H₁, hn⟩ :=
    exists_actualSliceLiteralCanonicalSectionPair ψ K m s d₀ e hd₀ hIdentity J' hJ' hFinal
  obtain ⟨T, ρ, fRaw, aRaw, wRaw, hArrow, hρ, hPair, Hraw, hspace, harrow, hwRaw,
    hTest, hpoint, hy, hRev⟩ :=
    exists_actualSliceReversedGraph_at_identity ψ K s d₀ e hs hd₀ hIdentity J' hJ' hFinal g hGraph hCan tRaw
  let t : (Δ[0] : SSet.{2}) ⟶ S.left :=
    SSet.const ((actualSliceStrictSourceComparison K).left.app (op ⦋0⦌) (overcategoryVertex (Edge.id k)))
  have ht : rightAnodyneExtensions t := rightAnodyneExtensions_actualSliceStrictIdentity K
  have heq : (m ≫ m') ≫ (Over.pullback b).map lTopInitialArrowCoefficientInclusion =
      (m ≫ s) ≫ (Over.pullback b).map j ≫
        (Over.pullback b).map (coefficientProjectionPre
          (opEdgeMap ((uliftStdIso.{1, 2} ⦋1⦌).inv ≫ e) ≫
            (HigherToposTheory.ToposShape.uliftOpIso X).inv) ZL) := by
    simpa only [Category.assoc] using congrArg (fun f ↦ m ≫ f) hEval
  have H := homotopicOver_canonicalPointedEval_baseChange b t ht K X T _ hArrow ρ hρ (m ≫ s) (m ≫ m') heq
  let : ((LTop.{0} : SSet.{2}).op).Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  have hQ : rightFibrations Q.hom := rightFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
    ((isRightFibration_iff_rightFibrations _).1 (isRightFibration_simplicialOvercategoryProjection _))
  obtain ⟨rFixed, hrFixed, Hfixed⟩ := exists_fixedCanonicalSectionPair_comparison b K hQ _ hPair
  have Hproj := homotopicOver_postcompose Hfixed ((Over.pullback b).map (lTopSliceSectionPairArrow K))
  obtain ⟨a, g', m₀, i₀, hLift, hUnmarked, _, _⟩ :=
    exists_canonicalSectionPair_lift_to_universalSections b K hQ rFixed hrFixed
  refine ⟨m, c, g, e, d₀, s, hM, hProj, hs, hIdentity, J', m', r₁, r₂, n, hJ', hFinal,
    hEval, H₂, H₁, hn, ρ, hPair, ?_, rFixed, hrFixed, Hfixed, ?_, a, g', m₀, i₀, hLift, hUnmarked,
    tRaw, fRaw, aRaw, wRaw, Hraw, hwRaw, hspace, harrow, hpoint, hTest, hGraph, hy, hRev⟩
  · simpa only [Category.assoc, ← Functor.map_comp, lTopSliceSectionComparison_comp_arrow] using H
  · have hiArrow : (Over.pullback b).map (lTopCanonicalSectionPairInclusion K) ≫
        (Over.pullback b).map (lTopSliceSectionPairArrow K) =
        (Over.pullback b).map (lTopCanonicalSectionPairArrow K) := by
      rw [← Functor.map_comp, lTopCanonicalSectionPairInclusion_comp_arrow]
    simpa only [Category.assoc, hiArrow] using Hproj

end Examples.ActualSliceExactMarkedCanonicalTwoPoint
