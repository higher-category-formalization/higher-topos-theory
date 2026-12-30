module

import all Examples.OriginalHemisphereJointInvertible
import all HigherToposTheory.Chapter6.OriginalHemisphereBoundaryAssembly

/-!
# Unconditional boundary identity comparison in the degree-one `B(ℤ/2) → *` model

Combines the newly proved fixed-sphere invertibility and corrected mate
component with the checked projected lower restriction equality in the moving
`B(ℤ/2)` fixture to obtain the full `HemisphereIdentityComparison` and the
projected boundary-unit equation for `B.boundary` unconditionally.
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

private theorem map_witness_tail₂ {α : Type*} {β : α → Type*} {γ : ∀ a, β a → Type*}
    {P₀ : Prop} {P₁ : α → Prop} {P₂ : ∀ a, β a → Prop} {P₃ Q R : ∀ a b, γ a b → Prop}
    (h : P₀ ∧ ∃ a b c, P₁ a ∧ P₂ a b ∧ P₃ a b c ∧ Q a b c)
    (f : ∀ a b c, P₂ a b → Q a b c → R a b c) :
    P₀ ∧ ∃ a b c, P₁ a ∧ P₂ a b ∧ P₃ a b c ∧ R a b c :=
  ⟨h.1, let ⟨a, b, c, h₁, h₂, h₃, hq⟩ := h.2; ⟨a, b, c, h₁, h₂, h₃, f a b c h₂ hq⟩⟩

set_option maxHeartbeats 1600000 in
private theorem degreeOne_boundaryAssembly_of_final
    (F : pullbackRightFunctor ambientFirst)
    (J' : nerve BG ⟶ boundarySlice (triangleEdgeInSlice ambientTriangle))
    (s : Over.mk (pointClass (strictChartVertex J' sourceTest)) ⟶
      fatHemisphereSourceInSlice (triangleEdgeInSlice ambientTriangle) 0)
    (hJ' : J' ≫ ambientProjection = ambientBased F)
    (ht : SimplicialMap.IsHFinal (SSet.yonedaEquiv
      (jointEnd (triangleEdgeInSlice ambientTriangle) 0 (strictChartVertex J' sourceTest) s)))
    (τ : SphereTruncation (overcategoryVertex ambientSecond) 1)
    (P : BoundarySourceProduct (triangleEdgeInSlice ambientTriangle) τ)
    (υ : SphereTruncation (overcategoryVertex (triangleEdgeInSlice ambientTriangle)) 0)
    (B : OriginalTriangleBoundary ambientTriangle τ P υ (typedSlicePullback ambientFirst F))
    (M : OriginalStrictHemisphereDiagram ambientTriangle (𝟙 BG) q 0 J')
    (hy : overcategoryVertex ambientFirst =
      chartVertex (ambientBased F) ambientFirstObject)
    (sphere : HomotopyCategory.mk (strictChartVertex (ambientBased F) (strictEvaluatedSphere q 0)) ≅
      HomotopyCategory.mk ((sphereSliceProjection ambientSecond).app _
        (overcategoryVertex τ.evaluation)))
    (equator : HomotopyCategory.mk (strictChartVertex (ambientBased F) ambientEquatorObject) ≅
      HomotopyCategory.mk (ambientProjection.app _ (overcategoryVertex υ.evaluation))) :
    let e := triangleEdgeInSlice ambientTriangle
    let γ := fixedSphereTransportClass ambientTriangle (𝟙 BG) q 0 J' (P := P)
      M.product M.product_categorical s
    ∃ (_hγ : IsIso γ)
      (m : pointRepresentable (strictChartVertex J' P₀) ⟶
        pointRepresentable (overcategoryVertex P.evaluation))
      (S : pointRepresentable (strictChartVertex J' sourceTest) ⟶
        fatHemisphereSourceInSlice e 0)
      (T : pointRepresentable (strictChartVertex J' ambientTargetObject) ⟶
        fatHemisphereTargetInSlice e 0)
      (t : fatHemisphereTargetInSlice e 0 ⟶
        pointRepresentable (overcategoryVertex υ.evaluation))
      (L : (Δ[1] : SSet.{1}) ⟶ (fatHemisphereTargetInSlice e 0).left)
      (W : HemisphereIdentityComparison (nativeBoundaryRepresentableMap e 0 τ P υ) M.restriction),
      let η := transportMateComponent ambientTriangle (𝟙 BG) q 0 B (ambientBased F) (ambientBased F)
        J' hJ' sphere (asIso γ)
      categoricalEquivalences m.left ∧
      HasFixedSphereTransport ambientTriangle (𝟙 BG) q 0 J' M.product m s ∧
      Nonempty (HemisphereChartPrism (chartIdentity (strictChartVertex J' sourceTest) ≫ S) s) ∧
      thinToFatTargetInSlice e 0 ≫ t = (targetRepresentableComparisonData e 0 υ).val ∧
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
      L ≫ (fatHemisphereTargetInSlice e 0).hom =
        SSet.yonedaEquiv.symm (representedEdge M.restriction).edge ∧
      stdSimplex.δ 1 ≫ L =
        (chartIdentity (strictChartVertex J' sourceTest) ≫ S ≫
          fatHemisphereRestrictionInSlice e 0).left ∧
      stdSimplex.δ 0 ≫ L =
        (chartIdentity (strictChartVertex J' ambientTargetObject) ≫ T).left ∧
      Nonempty (HemisphereChartPrism (chartIdentity (overcategoryVertex P.evaluation))
        (chartIdentity (overcategoryVertex P.evaluation) ≫ W.source ≫ M.product ≫ m)) := by
  obtain ⟨equatorJ'⟩ := originalStrictEquatorEvaluationIso ambientTriangle (𝟙 BG) 0
    (ambientBased F) J' hJ' υ equator
  obtain ⟨hγ, m, _, _, S, T, tAbs, t, hmCat, _, hms, _, hKSs, _, _, _, _, _, htNat, _, hImp⟩ :=
    exists_originalHemisphereIdentityComparison_of_jointFinal ambientTriangle (𝟙 BG) q 0 J'
      M s ht υ B (ambientBased F) (ambientBased F) hJ' sphere equatorJ'
  have hLower : projectedPointClass ambientProjection
      ((s ≫ fatHemisphereRestrictionInSlice (triangleEdgeInSlice ambientTriangle) 0) ≫ tAbs) =
      projectedPointClass ambientProjection
        ((chartIdentity (strictChartVertex J' sourceTest) ≫ M.restriction ≫ T) ≫ tAbs) :=
    (ambientEquatorTerminal F υ hy equator).hom_ext _ _
  obtain ⟨_, hUnit, L, W, hL, hL₁, hL₀, hWs, _⟩ := hImp hLower
  exact ⟨hγ, m, S, T, t, L, W, hmCat, hms, hKSs, htNat, hUnit, hL, hL₁, hL₀, hWs⟩

/-- In the moving degree-one `B(ℤ/2) → *` model (nonzero winding translation),
both compatibility premises are discharged for the corrected mate component,
yielding the full `HemisphereIdentityComparison` with the native boundary and
the projected boundary-unit class equation for `B.boundary`. -/
theorem degreeOne_boundaryIdentityComparison :
    let e := triangleEdgeInSlice ambientTriangle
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
        (υ : SphereTruncation (overcategoryVertex e) 0)
        (B : OriginalTriangleBoundary ambientTriangle τ P υ (typedSlicePullback ambientFirst F))
        (M : OriginalStrictHemisphereDiagram ambientTriangle (𝟙 BG) q 0 J')
        (_hy : overcategoryVertex ambientFirst =
          chartVertex (ambientBased F) ambientFirstObject)
        (sphere : HomotopyCategory.mk
            (strictChartVertex (ambientBased F) (strictEvaluatedSphere q 0)) ≅
          HomotopyCategory.mk ((sphereSliceProjection ambientSecond).app _
            (overcategoryVertex τ.evaluation)))
        (_equator : HomotopyCategory.mk
            (strictChartVertex (ambientBased F) ambientEquatorObject) ≅
          HomotopyCategory.mk (ambientProjection.app _ (overcategoryVertex υ.evaluation))),
        let γ := fixedSphereTransportClass ambientTriangle (𝟙 BG) q 0 J' (P := P)
          M.product M.product_categorical s
        ∃ (_hγ : IsIso γ)
          (m : pointRepresentable (strictChartVertex J' P₀) ⟶
            pointRepresentable (overcategoryVertex P.evaluation))
          (S : pointRepresentable (strictChartVertex J' sourceTest) ⟶
            fatHemisphereSourceInSlice e 0)
          (T : pointRepresentable (strictChartVertex J' ambientTargetObject) ⟶
            fatHemisphereTargetInSlice e 0)
          (t : fatHemisphereTargetInSlice e 0 ⟶
            pointRepresentable (overcategoryVertex υ.evaluation))
          (L : (Δ[1] : SSet.{1}) ⟶ (fatHemisphereTargetInSlice e 0).left)
          (W : HemisphereIdentityComparison (nativeBoundaryRepresentableMap e 0 τ P υ)
            M.restriction),
          let η := transportMateComponent ambientTriangle (𝟙 BG) q 0 B
            (ambientBased F) (ambientBased F) J' hJ' sphere (asIso γ)
          categoricalEquivalences m.left ∧
          HasFixedSphereTransport ambientTriangle (𝟙 BG) q 0 J' M.product m s ∧
          Nonempty (HemisphereChartPrism (chartIdentity (strictChartVertex J' sourceTest) ≫ S) s) ∧
          thinToFatTargetInSlice e 0 ≫ t = (targetRepresentableComparisonData e 0 υ).val ∧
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
          L ≫ (fatHemisphereTargetInSlice e 0).hom =
            SSet.yonedaEquiv.symm (representedEdge M.restriction).edge ∧
          stdSimplex.δ 1 ≫ L =
            (chartIdentity (strictChartVertex J' sourceTest) ≫ S ≫
              fatHemisphereRestrictionInSlice e 0).left ∧
          stdSimplex.δ 0 ≫ L =
            (chartIdentity (strictChartVertex J' ambientTargetObject) ≫ T).left ∧
          Nonempty (HemisphereChartPrism (chartIdentity (overcategoryVertex P.evaluation))
            (chartIdentity (overcategoryVertex P.evaluation) ≫ W.source ≫ M.product ≫ m)) :=
  map_witness_tail₂ degreeOne_jointEnd_final fun F J' s _ ht hJ' =>
    degreeOne_boundaryAssembly_of_final F J' s hJ' ht

end

end HigherToposTheory.Examples.OriginalHemisphereCartesianComparison
