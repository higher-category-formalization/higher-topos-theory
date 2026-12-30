module

import all Examples.OriginalHemisphereCartesianMate
import all HigherToposTheory.Chapter6.OriginalHemisphereBoundaryReflection

/-!
# Moving `B(ℤ/2) → *` witness for the reflected boundary comparison in `Disc(spaces/x)`

Unconditionally discharges the absolute-equator lower restriction equality in the
moving degree-one `B(ℤ/2) → *` model (`productTranslationClass.hom ≠ 𝟙 _`) on the
Cartesian-source boundary record `B.comparison = T.edge` for a single retained
equivalence pullback cylinder `(F, Hc, hHc)`, obtaining:

1. The intrinsic `0`-truncation reflection identifying `B.boundary` itself as the
   `0`-truncation of `(strictRestrictionEdge (𝟙 BG) q 0).map (ambientBased F)`.
2. For every choice of `0`-truncation localization units `(η_u, θ_u)` on the strict
   hemisphere source and target, an isomorphism in
   `Arrow (HomotopyCategory (truncatedObjects 0 (pointSlice spaces.{0} (ambientVertex ambientBG))))`
   between `B.discEdge` and the reflected strict boundary `discreteEdge δ`.
-/

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory KanSliceBaseChange SplitUniverseQuillen
open HigherToposTheory.RelativeHomotopyBoundary
open scoped Simplicial SSet.modelCategoryQuillen

namespace HigherToposTheory.Examples.OriginalHemisphereCartesianComparison

noncomputable section

set_option backward.isDefEq.respectTransparency false

open BifibrantSliceNerve

attribute [local instance] liftedModelCategory quasicategory_simplicialOvercategory
  quasicategory_fatOvercategory

local instance : ModelCategory SSet.{0} := kanQuillenModelCategory

local notation "⟪" e "⟫" => HomotopyCategory.homMk e

set_option maxHeartbeats 1800000 in
private theorem degreeOne_cartesianSource_reflectedBoundary_of_final
    (F : pullbackRightFunctor ambientFirst)
    (Hc : pullbackRightCylinder ambientFirst F)
    (J' : nerve BG ⟶ boundarySlice (triangleEdgeInSlice ambientTriangle))
    (s : Over.mk (pointClass (strictChartVertex J' sourceTest)) ⟶
      fatHemisphereSourceInSlice (triangleEdgeInSlice ambientTriangle) 0)
    (hHc : ∀ c, IsCartesianEdge (pullbackInterval ambientFirst).projection
      (IntervalCorrespondence.intervalEdge c ≫ Hc.hom))
    (hJ' : J' ≫ ambientProjection = ambientBased F)
    (ht : SimplicialMap.IsHFinal (SSet.yonedaEquiv
      (jointEnd (triangleEdgeInSlice ambientTriangle) 0 (strictChartVertex J' sourceTest) s)))
    (τ : SphereTruncation (overcategoryVertex ambientSecond) 1)
    (P : BoundarySourceProduct (triangleEdgeInSlice ambientTriangle) τ)
    (υ : SphereTruncation (overcategoryVertex (triangleEdgeInSlice ambientTriangle)) 0)
    (B₀ : OriginalTriangleBoundary ambientTriangle τ P υ (typedSlicePullback ambientFirst F))
    (M : OriginalStrictHemisphereDiagram ambientTriangle (𝟙 BG) q 0 J')
    (hy : overcategoryVertex ambientFirst =
      chartVertex (ambientBased F) ambientFirstObject)
    (sphere : HomotopyCategory.mk (strictChartVertex (ambientBased F) L) ≅
      HomotopyCategory.mk ((sphereSliceProjection ambientSecond).app _
        (overcategoryVertex τ.evaluation)))
    (equator : HomotopyCategory.mk (strictChartVertex (ambientBased F) ambientEquatorObject) ≅
      HomotopyCategory.mk (ambientProjection.app _ (overcategoryVertex υ.evaluation))) :
    let e := triangleEdgeInSlice ambientTriangle
    let CX := ambientBased F
    let F_pb := typedSlicePullback ambientFirst F
    let γ := fixedSphereTransportClass ambientTriangle (𝟙 BG) q 0 J' (P := P)
      M.product M.product_categorical s
    ∃ (T : OriginalCartesianSourceClass ambientFirst F Hc
        ((sphereSliceProjection ambientSecond).app _ (overcategoryVertex τ.evaluation))
        (ambientProjection.app _ (overcategoryVertex P.evaluation))
        (originalProductCartesianSquare ambientTriangle P))
      (B : OriginalTriangleBoundary ambientTriangle τ P υ F_pb)
      (_hB : B.comparison = T.edge)
      (_hγ : IsIso γ)
      (T_tgt : pointRepresentable (strictChartVertex J' ambientTargetObject) ⟶
        fatHemisphereTargetInSlice e 0)
      (t : fatHemisphereTargetInSlice e 0 ⟶
        pointRepresentable (overcategoryVertex υ.evaluation)),
      let η := transportMateComponent ambientTriangle (𝟙 BG) q 0 B CX CX J' hJ' sphere (asIso γ)
      (∀ (T' : OriginalCartesianSourceClass ambientFirst F Hc
          ((sphereSliceProjection ambientSecond).app _ (overcategoryVertex τ.evaluation))
          (ambientProjection.app _ (overcategoryVertex P.evaluation))
          (originalProductCartesianSquare ambientTriangle P))
        (B' : OriginalTriangleBoundary ambientTriangle τ P υ F_pb),
        B'.comparison = T'.edge →
        transportMateComponent ambientTriangle (𝟙 BG) q 0 B' CX CX J' hJ' sphere (asIso γ) = η) ∧
      projectedPointClass ambientProjection
          ((chartIdentity (strictChartVertex J' sourceTest) ≫ M.restriction ≫ T_tgt) ≫ t) ≫
          ⟪υ.unit.map ambientProjection⟫ =
        projectedRepresentedClass ambientProjection M.product ≫
          eqToHom (congrArg HomotopyCategory.mk
            (strictMateComponent_source ambientTriangle (𝟙 BG) q (i := 0) CX J' hJ').symm) ≫
          η.hom ≫ (mapHomotopyCategory F_pb).map sphere.hom ≫
          ⟪originalSphereUnit τ F_pb⟫ ≫
          ⟪B.boundary⟫ ∧
      (∃ (s_src : Edge (ambientProjection.app _ (overcategoryVertex P.evaluation))
            (strictChartVertex CX sourceTest))
        (t_src : Edge (ambientProjection.app _ (overcategoryVertex υ.evaluation))
            (strictChartVertex CX ambientTargetObject))
        (η₀ : Edge (strictChartVertex CX sourceTest)
            (F_pb.app _ ((sphereSliceProjection ambientSecond).app _ τ.object)))
        (θ₀ : Edge (strictChartVertex CX ambientTargetObject)
            (ambientProjection.app _ υ.object)),
        IsIso ⟪s_src⟫ ∧ IsIso ⟪t_src⟫ ∧
        IsLocalizationMorphism
          (truncatedObjectProperty 0 (pointSlice spaces.{0} (ambientVertex ambientBG)))
          (SSet.yonedaEquiv.symm η₀.edge) ∧
        IsLocalizationMorphism
          (truncatedObjectProperty 0 (pointSlice spaces.{0} (ambientVertex ambientBG)))
          (SSet.yonedaEquiv.symm θ₀.edge) ∧
        ⟪s_src⟫ ≫ ⟪η₀⟫ = ⟪B.sourceUnit⟫ ∧
        ⟪t_src⟫ ≫ ⟪θ₀⟫ = ⟪υ.unit.map ambientProjection⟫ ∧
        ⟪η₀⟫ ≫ ⟪B.boundary⟫ = ⟪(strictRestrictionEdge (𝟙 BG) q 0).map CX⟫ ≫ ⟪θ₀⟫) ∧
      ∀ {A' B' : (pointSlice spaces.{0} (ambientVertex ambientBG)) _⦋0⦌}
        (η_u : Edge (strictChartVertex CX sourceTest) A')
        (θ_u : Edge (strictChartVertex CX ambientTargetObject) B')
        (hη_u : IsLocalizationMorphism
          (truncatedObjectProperty 0 (pointSlice spaces.{0} (ambientVertex ambientBG)))
          (SSet.yonedaEquiv.symm η_u.edge))
        (hθ_u : IsLocalizationMorphism
          (truncatedObjectProperty 0 (pointSlice spaces.{0} (ambientVertex ambientBG)))
          (SSet.yonedaEquiv.symm θ_u.edge)),
        let hA' : IsTruncatedObject 0 A' :=
          ((isLocalizationMorphism_iff_isIso_precompose_edge _ η_u).1 hη_u).1
        let hB' : IsTruncatedObject 0 B' :=
          ((isLocalizationMorphism_iff_isIso_precompose_edge _ θ_u).1 hθ_u).1
        ∃ (δ : Edge A' B')
          (s' : Edge (F_pb.app _ ((sphereSliceProjection ambientSecond).app _ τ.object)) A')
          (t' : Edge (ambientProjection.app _ υ.object) B'),
          IsIso ⟪s'⟫ ∧ IsIso ⟪t'⟫ ∧
          ⟪η_u⟫ ≫ ⟪δ⟫ = ⟪(strictRestrictionEdge (𝟙 BG) q 0).map CX⟫ ≫ ⟪θ_u⟫ ∧
          ⟪B.boundary⟫ ≫ ⟪t'⟫ = ⟪s'⟫ ≫ ⟪δ⟫ ∧
          Nonempty (Arrow.mk ⟪B.discEdge⟫ ≅ Arrow.mk ⟪discreteEdge δ hA' hB'⟫) := by
  obtain ⟨equatorJ'⟩ := originalStrictEquatorEvaluationIso ambientTriangle (𝟙 BG) 0
    (ambientBased F) J' hJ' υ equator
  obtain ⟨T, B, hB, hγ, T_tgt, tAbs, t, hUniq, _, _, _, _, hImp⟩ :=
    exists_cartesianSource_reflectedBoundary_of_jointFinal ambientTriangle (𝟙 BG) q 0 J'
      M s ht υ F Hc hHc B₀.originalSphereUnit_isLocalization (ambientBased F) (ambientBased F)
      hJ' sphere equatorJ'
  have hLower : projectedPointClass ambientProjection
      ((s ≫ fatHemisphereRestrictionInSlice (triangleEdgeInSlice ambientTriangle) 0) ≫ tAbs) =
      projectedPointClass ambientProjection
        ((chartIdentity (strictChartVertex J' sourceTest) ≫ M.restriction ≫ T_tgt) ≫ tAbs) :=
    (ambientEquatorTerminal F υ hy equator).hom_ext _ _
  obtain ⟨hUnit, hIntr, hDisc⟩ := hImp hLower
  exact ⟨T, B, hB, hγ, T_tgt, t, hUniq, hUnit, hIntr, hDisc⟩

/-- Unconditional moving `B(ℤ/2) → *` witness (`productTranslationClass.hom ≠ 𝟙 _`)
for the reflected boundary comparison in `Disc(spaces/x)` on the Cartesian-source
record `B.comparison = T.edge`. -/
theorem degreeOne_cartesianSource_reflectedBoundary :
    let e := triangleEdgeInSlice ambientTriangle
    productTranslationClass.hom ≠ 𝟙 _ ∧
    ∃ (F : pullbackRightFunctor ambientFirst)
      (Hc : pullbackRightCylinder ambientFirst F)
      (J' : nerve BG ⟶ boundarySlice e)
      (s : Over.mk (pointClass (strictChartVertex J' sourceTest)) ⟶ fatHemisphereSourceInSlice e 0),
      (∀ c, IsCartesianEdge (pullbackInterval ambientFirst).projection
        (IntervalCorrespondence.intervalEdge c ≫ Hc.hom)) ∧
      categoricalEquivalences (typedSlicePullback ambientFirst F) ∧
      categoricalEquivalences (ambientBased F) ∧
      J' ≫ ambientProjection = ambientBased F ∧
      ambientTransportEndpoints J' s ∧
      ∀ (_hHc : ∀ c, IsCartesianEdge (pullbackInterval ambientFirst).projection
          (IntervalCorrespondence.intervalEdge c ≫ Hc.hom))
        (hJ' : J' ≫ ambientProjection = ambientBased F)
        (τ : SphereTruncation (overcategoryVertex ambientSecond) 1)
        (P : BoundarySourceProduct e τ)
        (υ : SphereTruncation (overcategoryVertex e) 0)
        (_B₀ : OriginalTriangleBoundary ambientTriangle τ P υ (typedSlicePullback ambientFirst F))
        (M : OriginalStrictHemisphereDiagram ambientTriangle (𝟙 BG) q 0 J')
        (_hy : overcategoryVertex ambientFirst =
          chartVertex (ambientBased F) ambientFirstObject)
        (sphere : HomotopyCategory.mk (strictChartVertex (ambientBased F) L) ≅
          HomotopyCategory.mk ((sphereSliceProjection ambientSecond).app _
            (overcategoryVertex τ.evaluation)))
        (_equator : HomotopyCategory.mk
            (strictChartVertex (ambientBased F) ambientEquatorObject) ≅
          HomotopyCategory.mk (ambientProjection.app _ (overcategoryVertex υ.evaluation))),
        let CX := ambientBased F
        let F_pb := typedSlicePullback ambientFirst F
        let γ := fixedSphereTransportClass ambientTriangle (𝟙 BG) q 0 J' (P := P)
          M.product M.product_categorical s
        ∃ (T : OriginalCartesianSourceClass ambientFirst F Hc
            ((sphereSliceProjection ambientSecond).app _ (overcategoryVertex τ.evaluation))
            (ambientProjection.app _ (overcategoryVertex P.evaluation))
            (originalProductCartesianSquare ambientTriangle P))
          (B : OriginalTriangleBoundary ambientTriangle τ P υ F_pb)
          (_hB : B.comparison = T.edge)
          (_hγ : IsIso γ)
          (T_tgt : pointRepresentable (strictChartVertex J' ambientTargetObject) ⟶
            fatHemisphereTargetInSlice e 0)
          (t : fatHemisphereTargetInSlice e 0 ⟶
            pointRepresentable (overcategoryVertex υ.evaluation)),
          let η := transportMateComponent ambientTriangle (𝟙 BG) q 0 B CX CX J' hJ' sphere (asIso γ)
          (∀ (T' : OriginalCartesianSourceClass ambientFirst F Hc
              ((sphereSliceProjection ambientSecond).app _ (overcategoryVertex τ.evaluation))
              (ambientProjection.app _ (overcategoryVertex P.evaluation))
              (originalProductCartesianSquare ambientTriangle P))
            (B' : OriginalTriangleBoundary ambientTriangle τ P υ F_pb),
            B'.comparison = T'.edge →
            transportMateComponent ambientTriangle (𝟙 BG) q 0 B' CX CX J' hJ' sphere (asIso γ) = η) ∧
          projectedPointClass ambientProjection
              ((chartIdentity (strictChartVertex J' sourceTest) ≫ M.restriction ≫ T_tgt) ≫ t) ≫
              ⟪υ.unit.map ambientProjection⟫ =
            projectedRepresentedClass ambientProjection M.product ≫
              eqToHom (congrArg HomotopyCategory.mk
                (strictMateComponent_source ambientTriangle (𝟙 BG) q (i := 0) CX J' hJ').symm) ≫
              η.hom ≫ (mapHomotopyCategory F_pb).map sphere.hom ≫
              ⟪originalSphereUnit τ F_pb⟫ ≫
              ⟪B.boundary⟫ ∧
          (∃ (s_src : Edge (ambientProjection.app _ (overcategoryVertex P.evaluation))
                (strictChartVertex CX sourceTest))
            (t_src : Edge (ambientProjection.app _ (overcategoryVertex υ.evaluation))
                (strictChartVertex CX ambientTargetObject))
            (η₀ : Edge (strictChartVertex CX sourceTest)
                (F_pb.app _ ((sphereSliceProjection ambientSecond).app _ τ.object)))
            (θ₀ : Edge (strictChartVertex CX ambientTargetObject)
                (ambientProjection.app _ υ.object)),
            IsIso ⟪s_src⟫ ∧ IsIso ⟪t_src⟫ ∧
            IsLocalizationMorphism
              (truncatedObjectProperty 0 (pointSlice spaces.{0} (ambientVertex ambientBG)))
              (SSet.yonedaEquiv.symm η₀.edge) ∧
            IsLocalizationMorphism
              (truncatedObjectProperty 0 (pointSlice spaces.{0} (ambientVertex ambientBG)))
              (SSet.yonedaEquiv.symm θ₀.edge) ∧
            ⟪s_src⟫ ≫ ⟪η₀⟫ = ⟪B.sourceUnit⟫ ∧
            ⟪t_src⟫ ≫ ⟪θ₀⟫ = ⟪υ.unit.map ambientProjection⟫ ∧
            ⟪η₀⟫ ≫ ⟪B.boundary⟫ = ⟪(strictRestrictionEdge (𝟙 BG) q 0).map CX⟫ ≫ ⟪θ₀⟫) ∧
          ∀ {A' B' : (pointSlice spaces.{0} (ambientVertex ambientBG)) _⦋0⦌}
            (η_u : Edge (strictChartVertex CX sourceTest) A')
            (θ_u : Edge (strictChartVertex CX ambientTargetObject) B')
            (hη_u : IsLocalizationMorphism
              (truncatedObjectProperty 0 (pointSlice spaces.{0} (ambientVertex ambientBG)))
              (SSet.yonedaEquiv.symm η_u.edge))
            (hθ_u : IsLocalizationMorphism
              (truncatedObjectProperty 0 (pointSlice spaces.{0} (ambientVertex ambientBG)))
              (SSet.yonedaEquiv.symm θ_u.edge)),
            let hA' : IsTruncatedObject 0 A' :=
              ((isLocalizationMorphism_iff_isIso_precompose_edge _ η_u).1 hη_u).1
            let hB' : IsTruncatedObject 0 B' :=
              ((isLocalizationMorphism_iff_isIso_precompose_edge _ θ_u).1 hθ_u).1
            ∃ (δ : Edge A' B')
              (s' : Edge (F_pb.app _ ((sphereSliceProjection ambientSecond).app _ τ.object)) A')
              (t' : Edge (ambientProjection.app _ υ.object) B'),
              IsIso ⟪s'⟫ ∧ IsIso ⟪t'⟫ ∧
              ⟪η_u⟫ ≫ ⟪δ⟫ = ⟪(strictRestrictionEdge (𝟙 BG) q 0).map CX⟫ ≫ ⟪θ_u⟫ ∧
              ⟪B.boundary⟫ ≫ ⟪t'⟫ = ⟪s'⟫ ≫ ⟪δ⟫ ∧
              Nonempty (Arrow.mk ⟪B.discEdge⟫ ≅ Arrow.mk ⟪discreteEdge δ hA' hB'⟫) :=
  map_witness_tail₄ degreeOne_cartesianSource_retainedTransport
    fun F Hc J' s _ _ _ _ ht hHc hJ' τ P υ B₀ M hy sphere equator =>
      degreeOne_cartesianSource_reflectedBoundary_of_final F Hc J' s hHc hJ' ht τ P υ B₀ M hy
        sphere equator

end

end HigherToposTheory.Examples.OriginalHemisphereCartesianComparison
