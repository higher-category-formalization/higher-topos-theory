module

import HigherToposTheory.Chapter7.ToposShape.ActualSliceFullFaithfulness
import HigherToposTheory.Chapter7.ToposShape.ActualSliceClassifierFiber
import all HigherToposTheory.Chapter7.ToposShape.ActualSliceOppositeInverseImage
import all HigherToposTheory.Chapter7.ToposShape.LTopCoefficientFibrations
import all HigherToposTheory.Chapter3.CartesianClassifierCoefficientComparison
import HigherToposTheory.Chapter3.UniversalRightFibrationRepresentability
import all Examples.CofilteredSliceConeComparison

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed SSet
open HigherToposTheory HigherToposTheory.EtaleSliceFibration HigherToposTheory.ToposShape
open HigherToposTheory.SliceClassification LeanFormalizations.Quasicategories
open scoped Simplicial

namespace Examples.ActualSliceGraphEquivalence

set_option maxHeartbeats 1400000 in
set_option backward.isDefEq.respectTransparency false in
/-- The full mapping fiber containing the point-to-two-point inclusion
maps to section pairs by the actual graph, retaining the same inverse
image at every map in the fiber. The attached family for the target
uses the same graph and the full classifier evaluation. -/
theorem exists_graphEquivalence_finiteInclusion :
    let C := spaces.{0}
    let I := (Δ[1] : SSet.{1})
    let K := spaces.ofKan (discreteKan (Fin 1))
    let L := spaces.ofKan (discreteKan (Fin 2))
    let A := (Δ[0] : SSet.{1})
    let e : I ⟶ C := SSet.yonedaEquiv.symm
      Examples.CofilteredSliceConeComparison.finiteInclusion.edge
    let T := cylinderMappingFiber K L
    let P := fixedTargetArrowFiber (SSet.const K : (Δ[0] : SSet.{1}) ⟶ C)
    let i : P ⟶ (ihom I).obj C := pullback.fst _ _
    let Q := fixedTargetArrowFiber (SSet.const L : A ⟶ C)
    let q := overcategoryToFixedTargetArrowFiber (SSet.const L : A ⟶ C)
    let k := SSet.yonedaEquiv.symm L
    let w : A ⟶ I := stdSimplex.δ 0
    let D := pushout k w
    let m : T ⟶ (ihom I).obj C := pullback.fst _ _
    ∃ (v : A ⟶ T) (t : (Δ[2] : SSet.{1}) ⟶ (ihom ((ihom I).obj C)).obj ((ihom I).obj C))
      (φ : C ⟶ P) (hφ : IsInverseImageFunctor φ) (x : P _⦋0⦌)
      (g : T ⟶ cylinderMappingFiber x (φ.app _ L)) (d : T ⟶ sectionPairs L P),
      cylinderFamilyPrism v = snd A I ≫ e ∧
      cylinderFamilyPrism g ≫ i = (m ▷ I) ≫ uncurry (stdSimplex.δ 2 ≫ t) ∧
      HasSimplicialHomotopyInverse g ∧
      d ≫ pullback.fst _ _ ≫ (pointedObjects P).ι = g ≫ pullback.fst _ _ ∧
      d ≫ pullback.snd _ _ = SSet.const (inverseImageVertex hφ) ∧
      categoricalEquivalences d ∧
      (∃ (ψ : C ⟶ Q) (hψ : IsInverseImageFunctor ψ) (z : Q _⦋0⦌) (hz : IsFinal Q z)
        (hq : IsInverseImageFunctor q) (δ : Edge z (ψ.app _ L)),
        SSet.yonedaEquiv.symm δ.edge ≫ pullback.fst _ _ =
          lift (SSet.const L ≫ curry (snd I C)) (𝟙 I) ≫ uncurry (stdSimplex.δ 2 ≫ t) ∧
        IsMapOfSectionPairs (isInfinityTopos_targetEvalFiber isInfinityTopos_spaces L)
          (.of_geometricMorphism (spaceSliceMorphism L)) (actualSliceCanonicalUnitEdge L)
          (isFinal_overcategoryVertex_id L) hψ δ hz hq) ∧
      (∃ (N : D ⟶ spaceSliceTopos L) (G : D ⟶ Q) (H : Q ⊗ D ⟶ (ihom I).obj C)
        (b : T ⟶ Q) (V : T ⊗ D ⟶ P),
        pushout.inl k w ≫ N = (spaceSliceMorphism L).inverseImage ∧
        AreHomotopic (N ≫ q) G ∧
        b ≫ pullback.fst _ _ = m ∧ V ≫ i = (b ▷ D) ≫ H ∧
        (∀ f : T ⟶ (inverseImageFunctors (spaceSliceTopos L) P : SSet.{1}),
          AreHomotopic (f ≫ (inverseImageFunctors (spaceSliceTopos L) P).ι ≫ (pre N).app P)
            (curry ((β_ D T).hom ≫ V)) → categoricalEquivalences f) ∧
        (b ▷ I) ≫ (Q ◁ pushout.inr k w) ≫ H = (m ▷ I) ≫ uncurry (stdSimplex.δ 2 ≫ t) ∧
        ∃ ψ : sliceClassifierSpaces.{0}.op ⟶ (LTop.{0} : SSet.{2}),
          ClassifiesCartesianFibration (targetEval C) (oppositeOfClassifier (ψ ≫ LTop.{0}.ι)) ∧
          SimplicialMap.IsFullyFaithful (SuppliedRepresentableSliceFunctor.ofLTop ψ).toRTop ∧
          Nonempty (HomotopyCategory.mk
            ((SuppliedRepresentableSliceFunctor.ofLTop ψ).toRTop.app (Opposite.op ⦋0⦌) (ULift.up L)) ≅
            HomotopyCategory.mk (spaceSliceVertex L)) ∧
          let U := SSet.uliftFunctor.{2, 1}
          let B := sliceClassifierSpaces.{0}
          let χ := actualSliceRawClassifierDiagram ψ
          let Z := cartesianClassifierPullback χ
          let X := actualSliceRawClassifierCoefficient ψ L
          let S := Over.mk (U.map (pullback.fst (targetEval C) (SSet.const L : A ⟶ C) ≫ arrowEndpoint C 0))
          let β := actualSliceOppositeBase ψ
          let z : (Δ[0] : SSet.{2}) ⟶ B := SSet.const (ULift.up L)
          let R := (Over.pullback β).obj (Over.mk (simplicialOvercategoryProjection (z ≫ β)))
          let W := MarkedSSet.diagramParameter ((MarkedSSet.sharpOver B).obj S) (MarkedSSet.flat.obj (U.obj D))
          ∃ (c : U.obj ((ihom I).obj C) ⟶ Z.left.obj) (r : S ⟶ R)
            (u : U.obj (spaceSliceTopos L) ⟶ catInfinity.lift X) (s : W ⟶ Z),
            categoricalEquivalences u ∧
            s.left.hom = (Functor.Monoidal.μIso U Q D).hom ≫ U.map H ≫ c ∧
            SimplicialHomotopicOver (actualSliceStrictSourceComparison L ≫ r) (actualSliceClassifierSliceMap ψ L) ∧
            SimplicialHomotopicOver (r ≫ actualSliceClassifierForgetToRawCoefficient ψ L ≫
              classifierCoefficientComparisonOver χ X ≫ coefficientProjectionPre (U.map N ≫ u) Z)
              (actualSliceMarkedGraphTranspose (U.obj D) S Z s) ∧
            let k₀ : (Δ[0] : SSet.{2}) ⟶ B := SSet.const (ULift.up K)
            ∃ (δ : U.obj T ≅ pullback S.hom k₀)
              (f : T ⟶ (ihom (spaceSliceTopos L)).obj P),
              δ.hom ≫ pullback.fst _ _ = U.map b ∧
              AreHomotopic (f ≫ (pre N).app P) (curry ((β_ D T).hom ≫ V)) ∧
              ∃ f' : T ⟶ (inverseImageFunctors (spaceSliceTopos L) P : SSet.{1}),
                f' ≫ (inverseImageFunctors (spaceSliceTopos L) P).ι = f ∧ categoricalEquivalences f' ∧
                ∃ G₀ : pullback R.hom k₀ ⟶ U.obj (inverseImageFunctors (spaceSliceTopos L) P : SSet.{1}),
                  δ.hom ≫ ((Over.pullback k₀).map r).left ≫ G₀ = U.map f' ∧
                  categoricalEquivalences (((Over.pullback k₀).map r).left ≫ G₀) ∧
                  categoricalEquivalences ((Over.pullback k₀).map r).left) ∧
      ∀ f : T ⟶ (inverseImageFunctors (spaceSliceTopos L) P : SSet.{1}),
        AreHomotopic (f ≫ sectionComparison (.of_geometricMorphism (spaceSliceMorphism L))
          (actualSliceCanonicalUnitEdge L) (isFinal_overcategoryVertex_id L) P) d →
        categoricalEquivalences f := by
  intro C I K L A e T P i Q q k w D m
  let a : A ⟶ (ihom I).obj C := curry (fst I A ≫ e)
  have ha₀ : a ≫ arrowEndpoint C 0 = SSet.const K := by
    rw [show a = curry (fst I A ≫ e) from rfl, curry_arrowEndpoint, leftCylinderEndpoint, lift_fst_assoc]
    simpa only [stdSimplex.δ_one_eq_const, SSet.yonedaEquiv_symm_zero] using
      Examples.CofilteredSliceConeComparison.finiteInclusion.δ_one_yonedaEquiv_symm
  have ha₁ : a ≫ arrowEndpoint C 1 = SSet.const L := by
    rw [show a = curry (fst I A ≫ e) from rfl, curry_arrowEndpoint, leftCylinderEndpoint, lift_fst_assoc]
    simpa only [stdSimplex.δ_zero_eq_const, SSet.yonedaEquiv_symm_zero] using
      Examples.CofilteredSliceConeComparison.finiteInclusion.δ_zero_yonedaEquiv_symm
  have hPair : a ≫ arrowEndpoints C = SSet.const (K, L) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [arrowEndpoints, Category.assoc, lift_fst, SSet.const_comp]
      exact ha₀
    · rw [arrowEndpoints, Category.assoc, lift_snd, SSet.const_comp]
      exact ha₁
  let v : A ⟶ T := pullback.lift a (𝟙 A) (by simpa using hPair)
  have hv : cylinderFamilyPrism v = snd A I ≫ e := by
    rw [cylinderFamilyPrism, cylinderMappingFiberHomEquiv_uncurry, pullback.lift_fst, uncurry_curry,
      braiding_hom_fst_assoc]
  obtain ⟨j, l, _, hj, hJ, hEnd, hCoeff, hCart, hc, _, _, _⟩ :=
    exists_coherentActualSliceCoefficientSection.{0}
  obtain ⟨t, h₀, _, hInput, hVert, hStart, hSrc, hTgt⟩ :=
    exists_actualSliceGraphTriangle.{0} j l hj hJ hEnd hCoeff hCart hc
  obtain ⟨hφ, x, g, d, _, hg, hd₀, hd₁, hInv, hd, hTest⟩ :=
    exists_actualSliceFixedPair_sectionPair_equivalence K L
      j l hj hJ hEnd hCoeff hCart t h₀ hVert hStart hInput
  obtain ⟨hψ, hz, hq, δ, hδ, hPair⟩ :=
    exists_actualSliceIdentitySectionPair L j l hj hJ hEnd hCoeff hCart t h₀ hVert hStart hInput
  obtain ⟨N, G, hN, hNr, _, _, hNG, H, hBase, hL, hH, hEdges, hAt⟩ :=
    exists_actualSliceAttachedGraph L j l hj hJ hEnd hCoeff hCart t h₀ hVert hStart hInput
      hc hSrc (hTgt L)
  obtain ⟨b, V, hb, ha, hV, hTestV⟩ := exists_actualSliceAttachedMappingFiber K L
    j l hj hJ hEnd hCoeff hCart t h₀ hVert hStart hInput N H hN hNr hBase hL hH
  refine ⟨v, t, _, hφ, x, g, d, hv, hg, hInv, hd₀, hd₁, hd, ⟨_, hψ, _, hz, hq, δ, hδ, hPair⟩,
    ⟨N, G, H, b, V, hN, hNG, hb, hV, hTestV, ?_, ?_⟩, hTest⟩
  · rw [hH, ← Category.assoc, ← comp_whiskerRight, hb]
  · obtain ⟨ψ, hψ⟩ := exists_spacesSliceLTopClassifier.{0}
    obtain ⟨c, hc, hCart, he⟩ := exists_actualSliceOriginalMarkedCoefficientChart hψ
    obtain ⟨r, u, s, hu, hs, hr, _, h⟩ := exists_actualSliceAttachedClassifier ψ L D c hc hCart
      he.categoricalEquivalences N G H hNG hBase hEdges hAt
    obtain ⟨δ, _, _, f, hδ, _, _, _, _, hf, f', hf', hEq', G₀, _, hG₀, hCE, hFiber⟩ :=
      exists_actualSliceClassifierFiberComparison ψ K L D c hc hCart he.categoricalEquivalences
        b V H N r u s hu hb ha hV hs (by simpa only [Category.assoc] using h) hTestV
    exact ⟨ψ, hψ, isFullyFaithful_representableSliceFunctor hψ,
      nonempty_iso_representableSliceFunctor_spaceSliceVertex hψ L, c, r, u, s, hu, hs, hr, h, δ, f, hδ, hf, f', hf', hEq', G₀, hG₀, hCE, hFiber⟩

end Examples.ActualSliceGraphEquivalence
