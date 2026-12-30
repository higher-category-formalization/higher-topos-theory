module

import all HigherToposTheory.Chapter7.RelativeBandFunctor.GeometricCanonicalSliceMarking
import all HigherToposTheory.Chapter7.RelativeBandFunctor.ClassifierMarkEquation
import all HigherToposTheory.Chapter7.RelativeBandFunctor.BandSource
import all HigherToposTheory.Chapter7.RelativeBandFunctor.FinalConstantProjection
import all HigherToposTheory.Chapter7.RelativeBandFunctor.BandInverseImageProjection
import all HigherToposTheory.Chapter7.BandedGerbeArrowInvariance

/-! # The classifier marking equation on a geometric slice pullback -/

open CategoryTheory Limits MonoidalCategory Opposite SSet
open HigherToposTheory.BandedGerbeCompatibility HigherToposTheory.BandedGerbeArrowInvariance
open HigherToposTheory.BandedGerbeBaseChange
open HigherToposTheory.GerbeCohomologyClassification
open LeanFormalizations.Quasicategories (IsFinal)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory.RelativeBandFunctor

set_option maxHeartbeats 1800000 in
set_option backward.isDefEq.respectTransparency false in
private theorem classifierMap_comp_iff_inducedSliceEndOfBanding_geometric
    {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X) (m : ℕ)
    {f g : (unbandedGerbes X (m + 2) : SSet.{u + 1}) _⦋0⦌} (s : Edge f g)
    (P : SlicePullback
      (SSet.const ((unbandedGerbesTarget X (m + 2)).app (op ⦋0⦌) f))
      (SSet.const ((unbandedGerbesTarget X (m + 2)).app (op ⦋0⦌) g))
      (SSet.yonedaEquiv.symm (s.map (unbandedGerbesTarget X (m + 2))).edge)) :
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
      (relativeBandHomotopyFunctor hX m).map (homMk s) ≫ ν = μ ↔
        inducedSliceEndOfBanding φ.sourceTopos A_S hqf hlf hf₁ hf₂ hqp hlp hp₁ hp₂ bf bp
          (homMk (gerbeEdgeSliceEdge s P)) = 𝟙 _ := by
  intro S Y XS XY fₛ gᵧ gₛ _ _ _ _ _ c hc A _ η qS hqS hlS pS rS hpS hrS qY hqY hlY pY rY hpY hrY
    A_S hAS A_Y hAY qf hqf hlf pf₁ pf₂ hf₁ hf₂ qg hqg hlg pg₁ pg₂ hg₁ hg₂ qp hqp hlp pp₁ pp₂ hp₁ hp₂
    bf bg φ hφ cart D_f D_g μ₀ μ₁ μ ν hμ hν bp
  let : GrpObj (HomotopyCategory.mk A_S.val) := hAS.symm ▸ constantSliceGrpObj hqS hlS hpS hrS
  let : GrpObj (HomotopyCategory.mk A_Y.val) := hAY.symm ▸ constantSliceGrpObj hqY hlY hpY hrY
  let a := slicePullbackConstantIso hX P hqS hlS hpS hrS hqY hlY hpY hrY A_S hAS A_Y hAY
  have ha := isMonHom_slicePullbackConstantIso hX P φ hφ hqS hlS hpS hrS hqY hlY hpY hrY A_S hAS A_Y hAY
  have hGeo := canonicalMarking_comp_iff_inducedSliceEndOfBanding_geometric hX m s P A_S A_Y
    hqf hlf hf₁ hf₂ hqg hlg hg₁ hg₂ hqp hlp hp₁ hp₂ bf bg φ hφ a ha (cart := cart)
  have hMark := classifierMap_comp_eq_marking_iff_slice hX m s hc P μ ν η
    hqS hlS hpS hrS pY rY μ₀ μ₁ hμ hν
  let M := SSet.mapHomotopyCategory P.functor
  let ψ := relativeBandSliceMap hX m s P
  let β₀ := (D_f.markingOfBanding hqf hlf hf₁ hf₂ bf).hom
  let β₁ := (D_g.markingOfBanding hqg hlg hg₁ hg₂ bg).hom
  let k := pullbackConstantSliceMap P pY rY hqS hlS hpS hrS
  have hk : a.hom ≫ eqToHom (congrArg HomotopyCategory.mk hAS) =
      M.map (eqToHom (congrArg HomotopyCategory.mk hAY)) ≫ k := by
    dsimp only [a, slicePullbackConstantIso, Iso.trans_hom, eqToIso.hom]
    rw [eqToHom_map]
    simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id, Category.id_comp]
    rfl
  have hComp : (ψ ≫ M.map β₁ ≫ a.hom) ≫ eqToHom (congrArg HomotopyCategory.mk hAS) = ψ ≫ M.map μ₁ ≫ k := by
    dsimp only [μ₁]
    rw [Functor.map_comp]
    simp only [Category.assoc, hk, β₁]
  refine hMark.trans ((?_ : ψ ≫ M.map μ₁ ≫ k = μ₀ ↔ ψ ≫ M.map β₁ ≫ a.hom = β₀).trans ?_)
  · rw [← hComp]
    exact cancel_mono _
  · exact hGeo

end HigherToposTheory.RelativeBandFunctor
