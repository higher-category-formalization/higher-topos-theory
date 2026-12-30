module

import all Examples.OriginalHemisphereJointFinal
import all HigherToposTheory.Chapter6.OriginalHemisphereJointInvertible

/-! Fixed-sphere invertibility for the actual degree-one `B(ℤ/2) → *` example. -/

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

private theorem map_witness_tail {α : Type*} {β : α → Type*} {γ : ∀ a, β a → Type*}
    {P₀ : Prop} {P₁ : α → Prop} {P₂ : ∀ a, β a → Prop} {P₃ Q R : ∀ a b, γ a b → Prop}
    (h : P₀ ∧ ∃ a b c, P₁ a ∧ P₂ a b ∧ P₃ a b c ∧ Q a b c)
    (f : ∀ a b c, Q a b c → R a b c) :
    P₀ ∧ ∃ a b c, P₁ a ∧ P₂ a b ∧ P₃ a b c ∧ R a b c :=
  ⟨h.1, let ⟨a, b, c, h₁, h₂, h₃, hq⟩ := h.2; ⟨a, b, c, h₁, h₂, h₃, f a b c hq⟩⟩

private theorem degreeOne_fixedSphereTransport_of_final
    (J' : nerve BG ⟶ boundarySlice (triangleEdgeInSlice ambientTriangle))
    (s : Over.mk (pointClass (strictChartVertex J' sourceTest)) ⟶
      fatHemisphereSourceInSlice (triangleEdgeInSlice ambientTriangle) 0)
    (ht : SimplicialMap.IsHFinal (SSet.yonedaEquiv
      (jointEnd (triangleEdgeInSlice ambientTriangle) 0 (strictChartVertex J' sourceTest) s)))
    (τ : SphereTruncation (overcategoryVertex ambientSecond) 1)
    (P : BoundarySourceProduct (triangleEdgeInSlice ambientTriangle) τ)
    (M : OriginalStrictHemisphereDiagram ambientTriangle (𝟙 BG) q 0 J') :
    IsIso (fixedSphereTransportClass ambientTriangle (𝟙 BG) q 0 J' (P := P)
      M.product M.product_categorical s) ∧
    ∀ {υ : SphereTruncation (overcategoryVertex (triangleEdgeInSlice ambientTriangle)) 0}
      {G : pointSlice spaces.{0} (ambientVertex ambientBG) ⟶
        pointSlice spaces.{0} (ambientVertex ambientBG)}
      (B : OriginalTriangleBoundary ambientTriangle τ P υ G)
      (CX CY : nerve BG ⟶ pointSlice spaces.{0} (ambientVertex ambientBG))
      (hJ' : J' ≫ ambientProjection = CX)
      (sphere : HomotopyCategory.mk (strictChartVertex CY (strictEvaluatedSphere q 0)) ≅
        HomotopyCategory.mk ((sphereSliceProjection ambientSecond).app _
          (overcategoryVertex τ.evaluation))),
      let γ := fixedSphereTransportClass ambientTriangle (𝟙 BG) q 0 J' (P := P)
        M.product M.product_categorical s
      ∃ _hγ : IsIso γ,
        let η := transportMateComponent ambientTriangle (𝟙 BG) q 0 B CX CY J' hJ' sphere (asIso γ)
        γ = (strictProductProjectionIsoOf ambientTriangle (𝟙 BG) q B CX CY J' hJ' η sphere).hom ∧
        ∃ m : pointRepresentable (strictChartVertex J' P₀) ⟶
            pointRepresentable (overcategoryVertex P.evaluation),
          categoricalEquivalences m.left ∧
          projectedRepresentedClass ambientProjection m =
            (strictProductProjectionIsoOf ambientTriangle (𝟙 BG) q B CX CY J' hJ' η sphere).hom ∧
          HasFixedSphereTransport ambientTriangle (𝟙 BG) q 0 J' M.product m s :=
  ⟨fixedSphereTransportClass_isIso_of_jointFinal ambientTriangle (𝟙 BG) q 0 J'
      (P := P) M.product M.product_categorical s ht,
   fun B CX CY hJ'' sphere =>
      exists_fixedSphereTransport_of_jointFinal ambientTriangle (𝟙 BG) q 0 J' M s ht B
        CX CY hJ'' sphere⟩

/-- In the moving degree-one example (nonzero winding translation), the
transported source has an invertible fixed-sphere class for every strict
diagram, boundary and evaluation, and the corrected mate component realises
it with a literal fixed last-vertex sphere interval. -/
theorem degreeOne_fixedSphereTransport_isIso :
    let e := triangleEdgeInSlice ambientTriangle
    productTranslationClass.hom ≠ 𝟙 _ ∧
    ∃ (F : pullbackRightFunctor ambientFirst)
      (J' : nerve BG ⟶ boundarySlice e)
      (s : Over.mk (pointClass (strictChartVertex J' sourceTest)) ⟶ fatHemisphereSourceInSlice e 0),
      (pullbackInterval ambientFirst).IsAssociatedRight F ∧
      J' ≫ ambientProjection = ambientBased F ∧
      ambientTransportEndpoints J' s ∧
      ∀ (τ : SphereTruncation (overcategoryVertex ambientSecond) 1)
        (P : BoundarySourceProduct e τ)
        (M : OriginalStrictHemisphereDiagram ambientTriangle (𝟙 BG) q 0 J'),
        IsIso (fixedSphereTransportClass ambientTriangle (𝟙 BG) q 0 J' (P := P)
          M.product M.product_categorical s) ∧
        ∀ {υ : SphereTruncation (overcategoryVertex e) 0}
          {G : pointSlice spaces.{0} (ambientVertex ambientBG) ⟶
            pointSlice spaces.{0} (ambientVertex ambientBG)}
          (B : OriginalTriangleBoundary ambientTriangle τ P υ G)
          (CX CY : nerve BG ⟶ pointSlice spaces.{0} (ambientVertex ambientBG))
          (hJ' : J' ≫ ambientProjection = CX)
          (sphere : HomotopyCategory.mk (strictChartVertex CY (strictEvaluatedSphere q 0)) ≅
            HomotopyCategory.mk ((sphereSliceProjection ambientSecond).app _
              (overcategoryVertex τ.evaluation))),
          let γ := fixedSphereTransportClass ambientTriangle (𝟙 BG) q 0 J' (P := P)
            M.product M.product_categorical s
          ∃ _hγ : IsIso γ,
            let η := transportMateComponent ambientTriangle (𝟙 BG) q 0 B CX CY J' hJ' sphere (asIso γ)
            γ = (strictProductProjectionIsoOf ambientTriangle (𝟙 BG) q B CX CY J' hJ' η sphere).hom ∧
            ∃ m : pointRepresentable (strictChartVertex J' P₀) ⟶
                pointRepresentable (overcategoryVertex P.evaluation),
              categoricalEquivalences m.left ∧
              projectedRepresentedClass ambientProjection m =
                (strictProductProjectionIsoOf ambientTriangle (𝟙 BG) q B CX CY J' hJ' η sphere).hom ∧
              HasFixedSphereTransport ambientTriangle (𝟙 BG) q 0 J' M.product m s :=
  map_witness_tail degreeOne_jointEnd_final fun _ J' s ht =>
    degreeOne_fixedSphereTransport_of_final J' s ht

end

end HigherToposTheory.Examples.OriginalHemisphereCartesianComparison
