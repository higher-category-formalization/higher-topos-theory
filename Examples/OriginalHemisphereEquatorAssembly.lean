module

import all Examples.OriginalHemisphereBoundaryAssembly
import all Examples.OriginalHemisphereFinalEquator
import all HigherToposTheory.Chapter6.OriginalHemisphereEquatorAssembly

/-!
# Unconditional final-equator boundary comparison in the moving `B(ℤ/2) → *` model

Combines joint-cone finality (`degreeOne_jointEnd_final`), the explicit constant
limiting cone and identity zero-truncation (`SphereTruncation.ofFinalZero edgeFinal`),
and `exists_finalZero_originalHemisphereBoundaryAssembly` to discharge both the
equator evaluation isomorphism and the lower marked restriction equality without
any supplied equator comparison or vertex-alignment hypothesis.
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

private theorem map_witness_tail₃ {α : Type*} {β : α → Type*} {γ : ∀ a, β a → Type*}
    {P₀ : Prop} {P₁ : α → Prop} {P₂ : ∀ a, β a → Prop} {P₃ Q R : ∀ a b, γ a b → Prop}
    (h : P₀ ∧ ∃ a b c, P₁ a ∧ P₂ a b ∧ P₃ a b c ∧ Q a b c)
    (f : ∀ a b c, P₁ a → P₂ a b → Q a b c → R a b c) :
    P₀ ∧ ∃ a b c, P₁ a ∧ P₂ a b ∧ P₃ a b c ∧ R a b c :=
  ⟨h.1, let ⟨a, b, c, h₁, h₂, h₃, hq⟩ := h.2; ⟨a, b, c, h₁, h₂, h₃, f a b c h₁ h₂ hq⟩⟩

set_option maxHeartbeats 1800000 in
private theorem degreeOne_finalBoundaryAssembly_of_final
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
    ∃ (_hγ : IsIso γ)
      (m : pointRepresentable (strictChartVertex J' P₀) ⟶
        pointRepresentable (overcategoryVertex P.evaluation))
      (S : pointRepresentable (strictChartVertex J' sourceTest) ⟶
        fatHemisphereSourceInSlice e 0)
      (T : pointRepresentable (strictChartVertex J' ambientTargetObject) ⟶
        fatHemisphereTargetInSlice e 0)
      (tAbs t : fatHemisphereTargetInSlice e 0 ⟶ pointRepresentable d)
      (L : (Δ[1] : SSet.{1}) ⟶ (fatHemisphereTargetInSlice e 0).left)
      (W : HemisphereIdentityComparison (nativeBoundaryRepresentableMap e 0 τ P υ) M.restriction),
      let η := transportMateComponent ambientTriangle (𝟙 BG) q 0 B (ambientBased F) (ambientBased F)
        J' hJ' sphere (asIso γ)
      categoricalEquivalences m.left ∧
      HasFixedSphereTransport ambientTriangle (𝟙 BG) q 0 J' M.product m s ∧
      Nonempty (HemisphereChartPrism (chartIdentity (strictChartVertex J' sourceTest) ≫ S) s) ∧
      Nonempty (HemisphereChartPrism (s ≫ fatHemisphereRestrictionInSlice e 0)
        (chartIdentity (strictChartVertex J' sourceTest) ≫ M.restriction ≫ T)) ∧
      nativeJoinedLeg e 0 ≫ tAbs = evaluatedSphereToRepresentable e 0 υ ∧
      thinToFatTargetInSlice e 0 ≫ t = (targetRepresentableComparisonData e 0 υ).val ∧
      projectedPointClass ambientProjection ((s ≫ fatHemisphereRestrictionInSlice e 0) ≫ tAbs) =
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
      L ≫ (fatHemisphereTargetInSlice e 0).hom =
        SSet.yonedaEquiv.symm (representedEdge M.restriction).edge ∧
      stdSimplex.δ 1 ≫ L =
        (chartIdentity (strictChartVertex J' sourceTest) ≫ S ≫
          fatHemisphereRestrictionInSlice e 0).left ∧
      stdSimplex.δ 0 ≫ L =
        (chartIdentity (strictChartVertex J' ambientTargetObject) ≫ T).left ∧
      Nonempty (HemisphereChartPrism (chartIdentity (overcategoryVertex P.evaluation))
        (chartIdentity (overcategoryVertex P.evaluation) ≫ W.source ≫ M.product ≫ m)) := by
  obtain ⟨hterm⟩ := strictTerminal F hF
  exact exists_finalZero_originalHemisphereBoundaryAssembly ambientTriangle (𝟙 BG) q J'
    M s ht edgeFinal B (ambientBased F) (ambientBased F) hJ' hterm sphere

/-- Unconditional moving `B(ℤ/2) → *` boundary comparison at the explicit
final constant cone `SphereTruncation.ofFinalZero edgeFinal`, with no supplied
equator isomorphism or base-vertex alignment premise. -/
theorem degreeOne_finalBoundaryIdentityComparison :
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
        ∃ (_hγ : IsIso γ)
          (m : pointRepresentable (strictChartVertex J' P₀) ⟶
            pointRepresentable (overcategoryVertex P.evaluation))
          (S : pointRepresentable (strictChartVertex J' sourceTest) ⟶
            fatHemisphereSourceInSlice e 0)
          (T : pointRepresentable (strictChartVertex J' ambientTargetObject) ⟶
            fatHemisphereTargetInSlice e 0)
          (tAbs t : fatHemisphereTargetInSlice e 0 ⟶ pointRepresentable d)
          (L : (Δ[1] : SSet.{1}) ⟶ (fatHemisphereTargetInSlice e 0).left)
          (W : HemisphereIdentityComparison (nativeBoundaryRepresentableMap e 0 τ P υ)
            M.restriction),
          let η := transportMateComponent ambientTriangle (𝟙 BG) q 0 B
            (ambientBased F) (ambientBased F) J' hJ' sphere (asIso γ)
          categoricalEquivalences m.left ∧
          HasFixedSphereTransport ambientTriangle (𝟙 BG) q 0 J' M.product m s ∧
          Nonempty (HemisphereChartPrism (chartIdentity (strictChartVertex J' sourceTest) ≫ S) s) ∧
          Nonempty (HemisphereChartPrism (s ≫ fatHemisphereRestrictionInSlice e 0)
            (chartIdentity (strictChartVertex J' sourceTest) ≫ M.restriction ≫ T)) ∧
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
          L ≫ (fatHemisphereTargetInSlice e 0).hom =
            SSet.yonedaEquiv.symm (representedEdge M.restriction).edge ∧
          stdSimplex.δ 1 ≫ L =
            (chartIdentity (strictChartVertex J' sourceTest) ≫ S ≫
              fatHemisphereRestrictionInSlice e 0).left ∧
          stdSimplex.δ 0 ≫ L =
            (chartIdentity (strictChartVertex J' ambientTargetObject) ≫ T).left ∧
          Nonempty (HemisphereChartPrism (chartIdentity (overcategoryVertex P.evaluation))
            (chartIdentity (overcategoryVertex P.evaluation) ≫ W.source ≫ M.product ≫ m)) :=
  map_witness_tail₃ degreeOne_jointEnd_final fun F J' s hF _ ht hJ' =>
    degreeOne_finalBoundaryAssembly_of_final F J' s hF hJ' ht

end

end HigherToposTheory.Examples.OriginalHemisphereCartesianComparison
