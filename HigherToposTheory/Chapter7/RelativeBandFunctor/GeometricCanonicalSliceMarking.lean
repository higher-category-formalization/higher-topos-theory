module

import all HigherToposTheory.Chapter7.RelativeBandFunctor.CanonicalSliceMarking
import all HigherToposTheory.Chapter7.RelativeBandFunctor.BandInverseImageProjection
import all HigherToposTheory.Chapter7.BandedGerbeArrowInvariance

/-! # Canonical markings on genuine geometric slice pullbacks -/

open CategoryTheory Limits MonoidalCategory Opposite SSet
open HigherToposTheory.BandedGerbeCompatibility HigherToposTheory.BandedGerbeArrowInvariance
open HigherToposTheory.BandedGerbeBaseChange
open HigherToposTheory.GerbeCohomologyClassification
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod MonObj

universe u

namespace HigherToposTheory.RelativeBandFunctor

set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
/-- On the genuine geometric pullback of the target banding, the canonical
relative marking equation is equivalent to the fixed-band identity. -/
private theorem canonicalMarking_comp_iff_inducedSliceEndOfBanding_geometric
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
        [CartesianMonoidalCategory XS.HomotopyCategory] [CartesianMonoidalCategory XY.HomotopyCategory]
        (A : (truncatedObjects 0 XS : SSet.{u + 1}) _⦋0⦌) [GrpObj (HomotopyCategory.mk A.val)]
        (B : (truncatedObjects 0 XY : SSet.{u + 1}) _⦋0⦌) [GrpObj (HomotopyCategory.mk B.val)]
        {qf : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ XS}
        (hqf : simplicialJoinInr _ _ ≫ qf = coprod.desc (SSet.const fₛ) (SSet.const A.val))
        (hlf : IsLimitDiagram qf)
        {pf₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ qf)) fₛ}
        {pf₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ qf)) A.val}
        (hf₁ : SSet.yonedaEquiv.symm pf₁.edge = (simplicialJoinStdIso 0 0).inv ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qf)
        (hf₂ : SSet.yonedaEquiv.symm pf₂.edge = (simplicialJoinStdIso 0 0).inv ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qf)
        {qg : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ XY}
        (hqg : simplicialJoinInr _ _ ≫ qg = coprod.desc (SSet.const gᵧ) (SSet.const B.val))
        (hlg : IsLimitDiagram qg)
        {pg₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ qg)) gᵧ}
        {pg₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ qg)) B.val}
        (hg₁ : SSet.yonedaEquiv.symm pg₁.edge = (simplicialJoinStdIso 0 0).inv ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qg)
        (hg₂ : SSet.yonedaEquiv.symm pg₂.edge = (simplicialJoinStdIso 0 0).inv ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qg)
        {qp : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ XS}
        (hqp : simplicialJoinInr _ _ ≫ qp = coprod.desc (SSet.const gₛ) (SSet.const A.val))
        (hlp : IsLimitDiagram qp)
        {pp₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ qp)) gₛ}
        {pp₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ qp)) A.val}
        (hp₁ : SSet.yonedaEquiv.symm pp₁.edge = (simplicialJoinStdIso 0 0).inv ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qp)
        (hp₂ : SSet.yonedaEquiv.symm pp₂.edge = (simplicialJoinStdIso 0 0).inv ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qp)
        (bf : GerbeBanding (isInfinityTopos_simplicialOvercategory hX S) (m + 1) fₛ A hqf hlf hf₁ hf₂)
        (bg : GerbeBanding (isInfinityTopos_simplicialOvercategory hX Y) (m + 1) gᵧ B hqg hlg hg₁ hg₂)
        (φ : GeometricMorphism.{u, u + 1} XS XY) (hφ : φ.inverseImage = P.functor)
        (a : (SSet.mapHomotopyCategory P.functor).obj (HomotopyCategory.mk B.val) ≅
          HomotopyCategory.mk A.val)
        (ha : letI : PreservesFiniteProducts (SSet.mapHomotopyCategory P.functor) :=
            hφ ▸ preservesFiniteProducts_inverseImage φ
          letI : (SSet.mapHomotopyCategory P.functor).Monoidal :=
            Functor.Monoidal.ofChosenFiniteProducts _
          letI := (SSet.mapHomotopyCategory P.functor).grpObjObj (G := HomotopyCategory.mk B.val)
          IsMonHom a.hom)
        [cart : CartesianMonoidalCategory (sliceAt XS gₛ).HomotopyCategory],
      let D_f := gerbeBandDescentData hX m f
      let D_g := gerbeBandDescentData hX m g
      let bp := gerbeBanding_slicePullback_aux φ A B gᵧ hqg hlg hg₁ hg₂ bg P.functor hφ
        a ha hqp hlp hp₁ hp₂ (cart := cart)
      relativeBandSliceMap hX m s P ≫
          (SSet.mapHomotopyCategory P.functor).map (D_g.markingOfBanding hqg hlg hg₁ hg₂ bg).hom ≫ a.hom =
          (D_f.markingOfBanding hqf hlf hf₁ hf₂ bf).hom ↔
        inducedSliceEndOfBanding (isInfinityTopos_simplicialOvercategory hX S) A hqf hlf hf₁ hf₂
          hqp hlp hp₁ hp₂ bf bp (homMk (gerbeEdgeSliceEdge s P)) = 𝟙 _ := by
  intro S Y XS XY fₛ gᵧ gₛ _ _ _ _ A _ B _
    qf hqf hlf pf₁ pf₂ hf₁ hf₂ qg hqg hlg pg₁ pg₂ hg₁ hg₂ qp hqp hlp pp₁ pp₂ hp₁ hp₂
    bf bg φ hφ a ha cart D_f D_g bp
  have hGeo := gerbeBanding_slicePullback_aux_apexCoefficientMap φ hqg hlg hg₁ hg₂ bg
    A P.functor hφ a ha hqp hlp hp₁ hp₂ D_g.hq D_g.hlim (P.isLimitDiagram_comp_functor D_g.hlim)
  exact canonicalMarking_comp_iff_inducedSliceEndOfBanding hX m s P
    A B hqf hlf hf₁ hf₂ hqg hlg hg₁ hg₂ hqp hlp hp₁ hp₂ bf bg bp a.hom hGeo

end HigherToposTheory.RelativeBandFunctor
