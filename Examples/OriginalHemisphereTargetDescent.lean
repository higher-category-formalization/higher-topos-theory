module

import all Examples.OriginalHemisphereEquatorAssembly
import all HigherToposTheory.Chapter6.OriginalHemisphereTargetDescent

/-!
# Moving `B(ℤ/2) → *` witness for target cone finality and restriction-edge descent

Verifies on the moving degree-one `B(ℤ/2) → *` model (with nonzero winding
translation `productTranslationClass.hom ≠ 𝟙 _`) that the constructed target
mark at `SphereTruncation.ofFinalZero edgeFinal` is final in the unbased fat
target classifier, carries a marked restriction edge directly from the fat
restriction `s ≫ fatHemisphereRestrictionInSlice e 0`, and feeds back into
`exists_originalHemisphereBoundaryAssembly_of_finalRestrictionEdge`.
-/

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory KanSliceBaseChange SplitUniverseQuillen
open HigherToposTheory.RelativeHomotopyBoundary
open scoped Simplicial SSet.modelCategoryQuillen

namespace HigherToposTheory.Examples.OriginalHemisphereCartesianComparison

noncomputable section

set_option backward.isDefEq.respectTransparency false

attribute [local instance] quasicategory_simplicialOvercategory quasicategory_fatOvercategory

local instance : ModelCategory SSet.{0} := kanQuillenModelCategory

set_option maxHeartbeats 2200000 in
private theorem degreeOne_targetDescent_of_final
    (F : pullbackRightFunctor ambientFirst)
    (J' : nerve BG ⟶ boundarySlice (triangleEdgeInSlice ambientTriangle))
    (s : Over.mk (pointClass (strictChartVertex J' sourceTest)) ⟶
      fatHemisphereSourceInSlice (triangleEdgeInSlice ambientTriangle) 0)
    (hF : (pullbackInterval ambientFirst).IsAssociatedRight F)
    (hJ' : J' ≫ ambientProjection = ambientBased F)
    (ht : SimplicialMap.IsHFinal (SSet.yonedaEquiv
      (jointEnd (triangleEdgeInSlice ambientTriangle) 0 (strictChartVertex J' sourceTest) s)))
    (τ : SphereTruncation (overcategoryVertex ambientSecond) 1)
    (P : BoundarySourceProduct (triangleEdgeInSlice ambientTriangle) τ)
    (B : OriginalTriangleBoundary ambientTriangle τ P
      (SphereTruncation.ofFinalZero edgeFinal) (typedSlicePullback ambientFirst F))
    (M : OriginalStrictHemisphereDiagram ambientTriangle (𝟙 BG) q 0 J')
    (sphere : HomotopyCategory.mk (strictChartVertex (ambientBased F) (strictEvaluatedSphere q 0)) ≅
      HomotopyCategory.mk ((sphereSliceProjection ambientSecond).app _
        (overcategoryVertex τ.evaluation))) :
    let e := triangleEdgeInSlice ambientTriangle
    let υ := SphereTruncation.ofFinalZero edgeFinal
    let d := overcategoryVertex (Edge.id (overcategoryVertex e))
    let γ := fixedSphereTransportClass ambientTriangle (𝟙 BG) q 0 J' (P := P)
      M.product M.product_categorical s
    ∃ (w_b : Over.mk (pointClass (strictChartVertex J' ambientTargetObject)) ⟶
        fatHemisphereTargetInSlice e 0)
      (L₀ : (Δ[1] : SSet.{1}) ⟶ (fatHemisphereTargetInSlice e 0).left)
      (_hγ : IsIso γ)
      (equator : HomotopyCategory.mk (strictChartVertex J' ambientEquatorObject) ≅
        HomotopyCategory.mk d)
      (u : pointRepresentable (strictChartVertex J' ambientEquatorObject) ⟶
        pointRepresentable d)
      (m : pointRepresentable (strictChartVertex J' P₀) ⟶
        pointRepresentable (overcategoryVertex P.evaluation))
      (T : pointRepresentable (strictChartVertex J' ambientTargetObject) ⟶
        fatHemisphereTargetInSlice e 0)
      (tAbs t : fatHemisphereTargetInSlice e 0 ⟶ pointRepresentable d)
      (W : HemisphereIdentityComparison (nativeBoundaryRepresentableMap e 0 τ P υ)
        M.restriction),
      let η := transportMateComponent ambientTriangle (𝟙 BG) q 0 B
        (ambientBased F) (ambientBased F) J' hJ' sphere (asIso γ)
      SimplicialMap.IsHFinal (SSet.yonedaEquiv (w_b.left ≫ fatTargetUnbased e 0)) ∧
      HomotopyCategory.homMk (representedEdge u) = equator.hom ∧
      L₀ ≫ (fatHemisphereTargetInSlice e 0).hom =
        SSet.yonedaEquiv.symm (representedEdge M.restriction).edge ∧
      stdSimplex.δ 1 ≫ L₀ = (s ≫ fatHemisphereRestrictionInSlice e 0).left ∧
      stdSimplex.δ 0 ≫ L₀ = w_b.left ∧
      categoricalEquivalences m.left ∧
      HasFixedSphereTransport ambientTriangle (𝟙 BG) q 0 J' M.product m s ∧
      nativeJoinedLeg e 0 ≫ tAbs = evaluatedSphereToRepresentable e 0 υ ∧
      thinToFatTargetInSlice e 0 ≫ t = (targetRepresentableComparisonData e 0 υ).val ∧
      projectedPointClass ambientProjection
          ((s ≫ fatHemisphereRestrictionInSlice e 0) ≫ tAbs) =
        projectedPointClass ambientProjection
          ((chartIdentity (strictChartVertex J' sourceTest) ≫ M.restriction ≫ T) ≫ tAbs) ∧
      projectedPointClass ambientProjection
          ((chartIdentity (strictChartVertex J' sourceTest) ≫ M.restriction ≫ T) ≫ t) ≫
          HomotopyCategory.homMk (υ.unit.map ambientProjection) =
        projectedRepresentedClass ambientProjection M.product ≫
          eqToHom (congrArg HomotopyCategory.mk
            (strictMateComponent_source ambientTriangle (𝟙 BG) q (i := 0)
              (ambientBased F) J' hJ').symm) ≫
          η.hom ≫
          (mapHomotopyCategory (typedSlicePullback ambientFirst F)).map sphere.hom ≫
          HomotopyCategory.homMk (originalSphereUnit τ (typedSlicePullback ambientFirst F)) ≫
          HomotopyCategory.homMk B.boundary ∧
      Nonempty (HemisphereChartPrism (chartIdentity (overcategoryVertex P.evaluation))
        (chartIdentity (overcategoryVertex P.evaluation) ≫ W.source ≫ M.product ≫ m)) := by
  let e := triangleEdgeInSlice ambientTriangle
  let υ := SphereTruncation.ofFinalZero edgeFinal
  let d := overcategoryVertex (Edge.id (overcategoryVertex e))
  obtain ⟨hterm⟩ := strictTerminal F hF
  have hd_proj : IsFinal _ (ambientProjection.app _ d) :=
    (Chapter5.ArrowLimits.isFinal_iff_of_trivialKanFibrations _
      (triangleBoundaryProjection_trivialKanFibrations ambientTriangle) d).1
      (isFinal_overcategoryVertex_id _)
  obtain ⟨c⟩ := ((isTruncatedObject_neg_two_iff_isHFinal _).1
    ((isTruncatedObject_neg_two_iff_isFinal _).2 hd_proj)).isTerminal_homotopyCategory
  obtain ⟨eq₀⟩ := originalStrictEquatorEvaluationIso ambientTriangle (𝟙 BG) 0
    (ambientBased F) J' hJ' υ (hterm.uniqueUpToIso c)
  obtain ⟨u₀, hu₀, _⟩ := exists_representedEquivalence_of_iso eq₀
  have := representedInclusion_isIso ambientTriangle (𝟙 BG) q 0 J' M
  have hι : categoricalEquivalences M.inclusion.left :=
    representedEdge_categorical_of_isIso M.inclusion inferInstance
  obtain ⟨_, equatorMap₁, T₁, heqCat₁, _, hT₁, _⟩ :=
    exists_hemisphereConstantUpperMark e 0 υ M.inclusion hι u₀ hu₀
  obtain ⟨_, hw_b⟩ := constantUpperMark_isHFinal e 0 υ M.inclusion hι equatorMap₁ heqCat₁ T₁ hT₁
  let w_b := chartIdentity (strictChartVertex J' ambientTargetObject) ≫ T₁
  obtain ⟨tAbs₁, htAbs₁, hAbs₁⟩ := exists_fatTargetEvaluation_onJoinedCone e 0 υ
  obtain ⟨v, ⟨K⟩, _, _⟩ := exists_absoluteRestriction e 0 s
  have hpr₁ : Nonempty (HemisphereChartPrism (s ≫ fatHemisphereRestrictionInSlice e 0)
      (chartIdentity (strictChartVertex J' sourceTest) ≫ M.restriction ≫ T₁)) :=
    (absoluteEquator_prism_iff ambientTriangle 0 υ
      (s ≫ fatHemisphereRestrictionInSlice e 0)
      (chartIdentity (strictChartVertex J' sourceTest) ≫ M.restriction ≫ T₁)
      v K tAbs₁ htAbs₁ hAbs₁).2 (c.hom_ext _ _)
  obtain ⟨L₀, hL₀, hδ₁, hδ₀⟩ := (exists_markedTargetRestrictionEdge_iff e 0 M.restriction
    (s ≫ fatHemisphereRestrictionInSlice e 0) T₁).2 hpr₁
  obtain ⟨hγ, equator, m, u, _, _, T, tAbs, t, _, W, hmCat, hms, _, _, _, huEq, htAbs, htNat,
    hLower, hUnit, _, _, _, hWs⟩ :=
    exists_originalHemisphereBoundaryAssembly_of_finalRestrictionEdge ambientTriangle (𝟙 BG) q 0 J'
      M s ht υ B (ambientBased F) (ambientBased F) hJ' sphere w_b hw_b L₀ hL₀ hδ₁ hδ₀
  exact ⟨w_b, L₀, hγ, equator, u, m, T, tAbs, t, W, hw_b, huEq, hL₀, hδ₁, hδ₀, hmCat, hms,
    htAbs, htNat, hLower, hUnit, hWs⟩

/-- In the moving `B(ℤ/2) → *` model, produce an explicit final target cone
point `w_b` at `ambientTargetObject` and a marked restriction edge `L₀` over
`representedEdge M.restriction` starting at the actual fat restriction
`s ≫ fatHemisphereRestrictionInSlice e 0`, then recover the equator evaluation
isomorphism, the lower marked restriction equality, and the full boundary
comparison via `exists_originalHemisphereBoundaryAssembly_of_finalRestrictionEdge`. -/
theorem degreeOne_targetDescent_boundaryComparison :
    let e := triangleEdgeInSlice ambientTriangle
    let υ := SphereTruncation.ofFinalZero edgeFinal
    let d := overcategoryVertex (Edge.id (overcategoryVertex e))
    productTranslationClass.hom ≠ 𝟙 _ ∧
    ∃ (F : pullbackRightFunctor ambientFirst)
      (J' : nerve BG ⟶ boundarySlice e)
      (s : Over.mk (pointClass (strictChartVertex J' sourceTest)) ⟶ fatHemisphereSourceInSlice e 0),
      (pullbackInterval ambientFirst).IsAssociatedRight F ∧
      J' ≫ ambientProjection = ambientBased F ∧
      ambientTransportEndpoints J' s ∧
      ∀ (hJ' : J' ≫ ambientProjection = ambientBased F)
        (τ : SphereTruncation (overcategoryVertex ambientSecond) 1)
        (P : BoundarySourceProduct e τ)
        (B : OriginalTriangleBoundary ambientTriangle τ P υ (typedSlicePullback ambientFirst F))
        (M : OriginalStrictHemisphereDiagram ambientTriangle (𝟙 BG) q 0 J')
        (sphere : HomotopyCategory.mk
            (strictChartVertex (ambientBased F) (strictEvaluatedSphere q 0)) ≅
          HomotopyCategory.mk ((sphereSliceProjection ambientSecond).app _
            (overcategoryVertex τ.evaluation))),
        let γ := fixedSphereTransportClass ambientTriangle (𝟙 BG) q 0 J' (P := P)
          M.product M.product_categorical s
        ∃ (w_b : Over.mk (pointClass (strictChartVertex J' ambientTargetObject)) ⟶
            fatHemisphereTargetInSlice e 0)
          (L₀ : (Δ[1] : SSet.{1}) ⟶ (fatHemisphereTargetInSlice e 0).left)
          (_hγ : IsIso γ)
          (equator : HomotopyCategory.mk (strictChartVertex J' ambientEquatorObject) ≅
            HomotopyCategory.mk d)
          (u : pointRepresentable (strictChartVertex J' ambientEquatorObject) ⟶
            pointRepresentable d)
          (m : pointRepresentable (strictChartVertex J' P₀) ⟶
            pointRepresentable (overcategoryVertex P.evaluation))
          (T : pointRepresentable (strictChartVertex J' ambientTargetObject) ⟶
            fatHemisphereTargetInSlice e 0)
          (tAbs t : fatHemisphereTargetInSlice e 0 ⟶ pointRepresentable d)
          (W : HemisphereIdentityComparison (nativeBoundaryRepresentableMap e 0 τ P υ)
            M.restriction),
          let η := transportMateComponent ambientTriangle (𝟙 BG) q 0 B
            (ambientBased F) (ambientBased F) J' hJ' sphere (asIso γ)
          SimplicialMap.IsHFinal (SSet.yonedaEquiv (w_b.left ≫ fatTargetUnbased e 0)) ∧
          HomotopyCategory.homMk (representedEdge u) = equator.hom ∧
          L₀ ≫ (fatHemisphereTargetInSlice e 0).hom =
            SSet.yonedaEquiv.symm (representedEdge M.restriction).edge ∧
          stdSimplex.δ 1 ≫ L₀ = (s ≫ fatHemisphereRestrictionInSlice e 0).left ∧
          stdSimplex.δ 0 ≫ L₀ = w_b.left ∧
          categoricalEquivalences m.left ∧
          HasFixedSphereTransport ambientTriangle (𝟙 BG) q 0 J' M.product m s ∧
          nativeJoinedLeg e 0 ≫ tAbs = evaluatedSphereToRepresentable e 0 υ ∧
          thinToFatTargetInSlice e 0 ≫ t = (targetRepresentableComparisonData e 0 υ).val ∧
          projectedPointClass ambientProjection
              ((s ≫ fatHemisphereRestrictionInSlice e 0) ≫ tAbs) =
            projectedPointClass ambientProjection
              ((chartIdentity (strictChartVertex J' sourceTest) ≫ M.restriction ≫ T) ≫ tAbs) ∧
          projectedPointClass ambientProjection
              ((chartIdentity (strictChartVertex J' sourceTest) ≫ M.restriction ≫ T) ≫ t) ≫
              HomotopyCategory.homMk (υ.unit.map ambientProjection) =
            projectedRepresentedClass ambientProjection M.product ≫
              eqToHom (congrArg HomotopyCategory.mk
                (strictMateComponent_source ambientTriangle (𝟙 BG) q (i := 0)
                  (ambientBased F) J' hJ').symm) ≫
              η.hom ≫
              (mapHomotopyCategory (typedSlicePullback ambientFirst F)).map sphere.hom ≫
              HomotopyCategory.homMk (originalSphereUnit τ (typedSlicePullback ambientFirst F)) ≫
              HomotopyCategory.homMk B.boundary ∧
          Nonempty (HemisphereChartPrism (chartIdentity (overcategoryVertex P.evaluation))
            (chartIdentity (overcategoryVertex P.evaluation) ≫ W.source ≫ M.product ≫ m)) :=
  map_witness_tail₃ degreeOne_jointEnd_final fun F J' s hF _ ht hJ' =>
    degreeOne_targetDescent_of_final F J' s hF hJ' ht

end

end HigherToposTheory.Examples.OriginalHemisphereCartesianComparison
