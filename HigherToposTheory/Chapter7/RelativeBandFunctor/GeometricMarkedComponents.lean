module

import all HigherToposTheory.Chapter7.RelativeBandFunctor.CanonicalGeometricMarkEquation
import all HigherToposTheory.Chapter7.RelativeBandFunctor.ClassifierMarkedVertices
import all HigherToposTheory.Chapter7.RelativeBandFunctor.BandSource
import all HigherToposTheory.Chapter7.RelativeBandFunctor.FinalConstantProjection
import all HigherToposTheory.Chapter7.RelativeBandFunctor.BandInverseImageProjection
import all HigherToposTheory.Chapter7.BandedGerbeArrowInvariance

/-! # The classifier marking equation on a geometric slice pullback -/

open CategoryTheory Limits MonoidalCategory Opposite SSet
open HigherToposTheory.BandedGerbeCompatibility HigherToposTheory.BandedGerbeArrowInvariance
open HigherToposTheory.BandedGerbeBaseChange
open HigherToposTheory.BandedGerbeMappingSpaces HigherToposTheory.GerbeCohomologyClassification
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory.RelativeBandFunctor

set_option maxHeartbeats 1800000 in
set_option backward.isDefEq.respectTransparency false in
private theorem isFixedBandComponent_classifierVertex_iff_geometric
    {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X) (m : ℕ)
    {f g : (unbandedGerbes X (m + 2) : SSet.{u + 1}) _⦋0⦌} (s : Edge f g)
    (e : Edge ((unbandedGerbesTarget X (m + 2)).app (op ⦋0⦌) f)
      ((unbandedGerbesTarget X (m + 2)).app (op ⦋0⦌) g))
    (he : s.map (unbandedGerbesTarget X (m + 2)) = e)
    (P : SlicePullback
      (SSet.const ((unbandedGerbesTarget X (m + 2)).app (op ⦋0⦌) f))
      (SSet.const ((unbandedGerbesTarget X (m + 2)).app (op ⦋0⦌) g))
      (SSet.yonedaEquiv.symm e.edge))
    (w : HomotopyCategory.mk (unbandedGerbeSliceVertex f) ⟶
      HomotopyCategory.mk (P.functor.app (op ⦋0⦌) (unbandedGerbeSliceVertex g)))
    (hw : HEq (gerbeEdgeSliceMap s (he.symm ▸ P)) w) :
    let S := (unbandedGerbesTarget X (m + 2)).app (op ⦋0⦌) f
    let Y := (unbandedGerbesTarget X (m + 2)).app (op ⦋0⦌) g
    let XS := sliceAt X S
    let XY := sliceAt X Y
    let fₛ := unbandedGerbeSliceVertex f
    let gᵧ := unbandedGerbeSliceVertex g
    let gₛ := P.functor.app (op ⦋0⦌) gᵧ
    ∀ [XS.Quasicategory] [XY.Quasicategory]
        [CartesianMonoidalCategory X.HomotopyCategory]
        [CartesianMonoidalCategory XS.HomotopyCategory] [CartesianMonoidalCategory XY.HomotopyCategory]
        {c : RelativeBand hX} (_hc : IsFinal X c.base) {A : X _⦋0⦌} [GrpObj (HomotopyCategory.mk A)]
        (η : (bandToSource hX).obj c ≅ HomotopyCategory.mk A)
        {qS : simplicialJoin (Δ[0] : SSet.{u + 1}) twoPoints ⟶ X}
        (hqS : simplicialJoinInr _ _ ≫ qS = coprod.desc (SSet.const S) (SSet.const A))
        (hlS : IsLimitDiagram qS)
        {pS : Edge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ qS)) S}
        {rS : Edge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ qS)) A}
        (hpS : SSet.yonedaEquiv.symm pS.edge = (simplicialJoinStdIso 0 0).inv ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qS)
        (hrS : SSet.yonedaEquiv.symm rS.edge = (simplicialJoinStdIso 0 0).inv ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qS)
        {qY : simplicialJoin (Δ[0] : SSet.{u + 1}) twoPoints ⟶ X}
        (hqY : simplicialJoinInr _ _ ≫ qY = coprod.desc (SSet.const Y) (SSet.const A))
        (hlY : IsLimitDiagram qY)
        {pY : Edge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ qY)) Y}
        {rY : Edge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ qY)) A}
        (hpY : SSet.yonedaEquiv.symm pY.edge = (simplicialJoinStdIso 0 0).inv ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qY)
        (hrY : SSet.yonedaEquiv.symm rY.edge = (simplicialJoinStdIso 0 0).inv ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qY)
        (A_S : (truncatedObjects 0 XS : SSet.{u + 1}) _⦋0⦌)
        (hAS : A_S.val = overcategoryVertex pS)
        (A_Y : (truncatedObjects 0 XY : SSet.{u + 1}) _⦋0⦌)
        (hAY : A_Y.val = overcategoryVertex pY),
      letI : GrpObj (HomotopyCategory.mk A_S.val) := hAS.symm ▸ constantSliceGrpObj hqS hlS hpS hrS
      letI : GrpObj (HomotopyCategory.mk A_Y.val) := hAY.symm ▸ constantSliceGrpObj hqY hlY hpY hrY
      ∀ {qf : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ XS}
        (hqf : simplicialJoinInr _ _ ≫ qf = coprod.desc (SSet.const fₛ) (SSet.const A_S.val))
        (hlf : IsLimitDiagram qf)
        {pf₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ qf)) fₛ}
        {pf₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ qf)) A_S.val}
        (hf₁ : SSet.yonedaEquiv.symm pf₁.edge = (simplicialJoinStdIso 0 0).inv ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qf)
        (hf₂ : SSet.yonedaEquiv.symm pf₂.edge = (simplicialJoinStdIso 0 0).inv ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qf)
        {qg : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ XY}
        (hqg : simplicialJoinInr _ _ ≫ qg = coprod.desc (SSet.const gᵧ) (SSet.const A_Y.val))
        (hlg : IsLimitDiagram qg)
        {pg₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ qg)) gᵧ}
        {pg₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ qg)) A_Y.val}
        (hg₁ : SSet.yonedaEquiv.symm pg₁.edge = (simplicialJoinStdIso 0 0).inv ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qg)
        (hg₂ : SSet.yonedaEquiv.symm pg₂.edge = (simplicialJoinStdIso 0 0).inv ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qg)
        {qp : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ XS}
        (hqp : simplicialJoinInr _ _ ≫ qp = coprod.desc (SSet.const gₛ) (SSet.const A_S.val))
        (hlp : IsLimitDiagram qp)
        {pp₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ qp)) gₛ}
        {pp₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ qp)) A_S.val}
        (hp₁ : SSet.yonedaEquiv.symm pp₁.edge = (simplicialJoinStdIso 0 0).inv ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qp)
        (hp₂ : SSet.yonedaEquiv.symm pp₂.edge = (simplicialJoinStdIso 0 0).inv ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qp)
        (bf : GerbeBanding (isInfinityTopos_simplicialOvercategory hX S) (m + 1) fₛ A_S hqf hlf hf₁ hf₂)
        (bg : GerbeBanding (isInfinityTopos_simplicialOvercategory hX Y) (m + 1) gᵧ A_Y hqg hlg hg₁ hg₂)
        (φ : GeometricMorphism.{u, u + 1} XS XY) (hφ : φ.inverseImage = P.functor)
        [cart : CartesianMonoidalCategory (sliceAt XS gₛ).HomotopyCategory],
      let D_f := gerbeBandDescentData hX m f
      let D_g := gerbeBandDescentData hX m g
      let μ₀ := (D_f.markingOfBanding hqf hlf hf₁ hf₂ bf).hom ≫ eqToHom (congrArg HomotopyCategory.mk hAS)
      let μ₁ := (D_g.markingOfBanding hqg hlg hg₁ hg₂ bg).hom ≫ eqToHom (congrArg HomotopyCategory.mk hAY)
      ∀ (μ : D_f.band ⟶ c) (ν : D_g.band ⟶ c)
        (_ : eqToHom (bandToSource_obj D_f.band).symm ≫ (bandToSource hX).map μ ≫ η.hom =
          homotopyCategoryMap (simplicialOvercategoryProjection (SSet.const S)) μ₀ ≫ sliceCoefficientProjection pS rS)
        (_ : eqToHom (bandToSource_obj D_g.band).symm ≫ (bandToSource hX).map ν ≫ η.hom =
          homotopyCategoryMap (simplicialOvercategoryProjection (SSet.const Y)) μ₁ ≫ sliceCoefficientProjection pY rY),
      let bp := gerbeBanding_slicePullback hX P φ hφ hqS hlS hpS hrS hqY hlY hpY hrY
        A_S hAS A_Y hAY gᵧ hqg hlg hg₁ hg₂ bg hqp hlp hp₁ hp₂ (cartSliceGS := cart)
      let χ := relativeBandFunctor hX m
      let a := classifierVertexOfMark hX m f μ
      let b := classifierVertexOfMark hX m g ν
      let f' := (pullback.fst χ (nerveMap (Over.forget c))).app (op ⦋0⦌) a
      let g' := (pullback.fst χ (nerveMap (Over.forget c))).app (op ⦋0⦌) b
      let s' : Edge f' g' := s.ofEq (classifierVertexOfMark_fst hX m f μ).symm
        (classifierVertexOfMark_fst hX m g ν).symm
      ∀ d : π₀ (leftMappingSpace f' g'),
        mapπ₀ (leftMappingSpaceMap (unbandedGerbesIncl X (m + 2)) f' g') d =
          (leftMappingSpaceComponentsEquiv _ _).symm (homMk (s'.map (unbandedGerbesIncl X (m + 2)))) →
        (isFixedBandComponent (m + 2) χ (Over.forget c) a b d ↔
          inducedSliceEndOfBanding φ.sourceTopos A_S hqf hlf hf₁ hf₂ hqp hlp hp₁ hp₂ bf bp w = 𝟙 _) := by
  subst e
  intro S Y XS XY fₛ gᵧ gₛ _ _ _ _ _ c hc A _ η qS hqS hlS pS rS hpS hrS qY hqY hlY pY rY hpY hrY
    A_S hAS A_Y hAY qf hqf hlf pf₁ pf₂ hf₁ hf₂ qg hqg hlg pg₁ pg₂ hg₁ hg₂ qp hqp hlp pp₁ pp₂ hp₁ hp₂
    bf bg φ hφ cart D_f D_g μ₀ μ₁ μ ν hμ hν bp χ a b f' g' s' d hd
  have hw' : homMk (gerbeEdgeSliceEdge s P) = w :=
    (gerbeEdgeSliceEdge_homMk s P).trans (eq_of_heq hw)
  rw [← hw']
  exact (isFixedBandComponent_classifierVertex_iff hX m s μ ν d hd).trans
    (classifierMap_comp_iff_inducedSliceEndOfBanding_geometric hX m s P hc η
      hqS hlS hpS hrS hqY hlY hpY hrY A_S hAS A_Y hAY hqf hlf hf₁ hf₂
      hqg hlg hg₁ hg₂ hqp hlp hp₁ hp₂ bf bg φ hφ (cart := cart) μ ν hμ hν)

end HigherToposTheory.RelativeBandFunctor
