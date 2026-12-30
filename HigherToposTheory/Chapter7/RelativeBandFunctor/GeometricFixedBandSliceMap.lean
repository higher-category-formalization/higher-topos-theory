module

import all HigherToposTheory.Chapter7.RelativeBandFunctor.FixedCoefficientSliceMap
import all HigherToposTheory.Chapter7.RelativeBandFunctor.CotensorCoherence
import all HigherToposTheory.Chapter7.RelativeBandFunctor.BandInverseImageProjection
import all HigherToposTheory.Chapter7.BandedGerbeArrowInvariance
import all HigherToposTheory.Chapter7.RelativeBandFunctor.ApexCoefficientMap

/-! # Fixed band transport on genuine geometric slice pullbacks -/

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory.BandedGerbeCompatibility HigherToposTheory.BandedGerbeArrowInvariance
open HigherToposTheory.BandedGerbeBaseChange
open HigherToposTheory.GerbeCohomologyClassification
open LeanFormalizations.Quasicategories (arrowEndpoint)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod MonObj

universe u

namespace HigherToposTheory.RelativeBandFunctor

set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
/-- On an actual coherent gerbe square, the prescribed fixed coefficient
endomorphism is uniquely detected by the geometric inverse image of the
target's sphere coefficient map. Its identity test holds in degree one. -/
private theorem existsUnique_fixedBandSliceEnd_geometric
    {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X) (m : ℕ)
    {f g : (unbandedGerbes X (m + 1) : SSet.{u + 1}) _⦋0⦌} (s : Edge f g)
    (P : SlicePullback
      (SSet.const ((unbandedGerbesTarget X (m + 1)).app (op ⦋0⦌) f))
      (SSet.const ((unbandedGerbesTarget X (m + 1)).app (op ⦋0⦌) g))
      (SSet.yonedaEquiv.symm (s.map (unbandedGerbesTarget X (m + 1))).edge)) :
    let S := (unbandedGerbesTarget X (m + 1)).app (op ⦋0⦌) f
    let Y := (unbandedGerbesTarget X (m + 1)).app (op ⦋0⦌) g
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
        (bf : GerbeBanding (isInfinityTopos_simplicialOvercategory hX S) m fₛ A hqf hlf hf₁ hf₂)
        (bg : GerbeBanding (isInfinityTopos_simplicialOvercategory hX Y) m gᵧ B hqg hlg hg₁ hg₂)
        (φ : GeometricMorphism.{u, u + 1} XS XY) (hφ : φ.inverseImage = P.functor)
        (a : (SSet.mapHomotopyCategory P.functor).obj (HomotopyCategory.mk B.val) ≅
          HomotopyCategory.mk A.val)
        (ha : letI : PreservesFiniteProducts (SSet.mapHomotopyCategory P.functor) :=
            hφ ▸ preservesFiniteProducts_inverseImage φ
          letI : (SSet.mapHomotopyCategory P.functor).Monoidal :=
            Functor.Monoidal.ofChosenFiniteProducts _
          letI := (SSet.mapHomotopyCategory P.functor).grpObjObj (G := HomotopyCategory.mk B.val)
          IsMonHom a.hom)
        [cart : CartesianMonoidalCategory (sliceAt XS gₛ).HomotopyCategory]
        (r : XS ⟶ sliceAt XS fₛ)
        (_hrAdj : IsQuasicategoryLeftAdjoint (simplicialOvercategoryProjection
          (SSet.const fₛ : (Δ[0] : SSet.{u + 1}) ⟶ XS)) r)
        (_adj : SSet.mapHomotopyCategory (simplicialOvercategoryProjection
          (SSet.const fₛ : (Δ[0] : SSet.{u + 1}) ⟶ XS)) ⊣ SSet.mapHomotopyCategory r)
        {Q : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[m + 1 + 1] : SSet.{u + 1}) ⟶
          (ihom (Δ[1] : SSet.{u + 1})).obj XS}
        (hQ : simplicialJoinInr _ _ ≫ Q = SSet.const
          (LeanFormalizations.Quasicategories.arrowVertexOfEdge (gerbeEdgeSliceEdge s P)))
        (_hlQ : IsLimitDiagram Q) (hl₀ : IsLimitDiagram (Q ≫ arrowEndpoint XS 0))
        (hl₁ : IsLimitDiagram (Q ≫ arrowEndpoint XS 1)),
      let bp := gerbeBanding_slicePullback_aux φ A B gᵧ hqg hlg hg₁ hg₂ bg P.functor hφ
        a ha hqp hlp hp₁ hp₂ (cart := cart)
      let J_f := SSet.mapHomotopyCategory (simplicialOvercategoryProjection
        (SSet.const fₛ : (Δ[0] : SSet.{u + 1}) ⟶ XS))
      let J_g := SSet.mapHomotopyCategory (simplicialOvercategoryProjection
        (SSet.const gᵧ : (Δ[0] : SSet.{u + 1}) ⟶ XY))
      let β_f := J_f.map bf.iso.hom ≫ eqToHom (congrArg HomotopyCategory.mk
        (simplicialOvercategoryProjection_overcategoryVertex pf₁)) ≫ homMk pf₂
      let β_g := J_g.map bg.iso.hom ≫ eqToHom (congrArg HomotopyCategory.mk
        (simplicialOvercategoryProjection_overcategoryVertex pg₁)) ≫ homMk pg₂
      have hq_gP : simplicialJoinInr _ _ ≫ (bg.piData.q ≫ P.functor) = SSet.const gₛ := by
        rw [← Category.assoc, bg.piData.hq, SSet.const_comp]
      have hapex : P.functor.app (op ⦋0⦌) (limitConeApex bg.piData.q) =
          limitConeApex (bg.piData.q ≫ P.functor) :=
        (SSet.yonedaEquiv_comp _ P.functor).symm.trans
          (congrArg SSet.yonedaEquiv (Category.assoc _ _ _))
      let c_g := limitConeApexIso (sphereCotensorArrowCone_base_one hQ) hl₁
        hq_gP (P.isLimitDiagram_comp_functor bg.piData.hlim)
      ∃! υ : HomotopyCategory.mk A.val ⟶ HomotopyCategory.mk A.val,
        (apexCoefficientMap bf.piData β_f (sphereCotensorArrowCone_base_zero hQ) hl₀ ≫ υ =
          homMk (sphereCotensorApexEdge Q) ≫ c_g.hom ≫
            eqToHom (congrArg HomotopyCategory.mk hapex.symm) ≫
            homotopyCategoryMap P.functor (apexCoefficientMap bg.piData β_g bg.piData.hq bg.piData.hlim) ≫
            a.hom) ∧
        (υ = 𝟙 _ ↔ inducedSliceEndOfBanding (isInfinityTopos_simplicialOvercategory hX S)
          A hqf hlf hf₁ hf₂ hqp hlp hp₁ hp₂ bf bp (homMk (gerbeEdgeSliceEdge s P)) = 𝟙 _) := by
  intro S Y XS XY fₛ gᵧ gₛ _ _ _ _ A _ B _
    qf hqf hlf pf₁ pf₂ hf₁ hf₂ qg hqg hlg pg₁ pg₂ hg₁ hg₂ qp hqp hlp pp₁ pp₂ hp₁ hp₂
    bf bg φ hφ a ha cart r hrAdj adj Q hQ hlQ hl₀ hl₁ bp J_f J_g β_f β_g hq_gP hapex c_g
  let J_p := SSet.mapHomotopyCategory (simplicialOvercategoryProjection
    (SSet.const gₛ : (Δ[0] : SSet.{u + 1}) ⟶ XS))
  let β_p := J_p.map bp.iso.hom ≫ eqToHom (congrArg HomotopyCategory.mk
    (simplicialOvercategoryProjection_overcategoryVertex pp₁)) ≫ homMk pp₂
  let hgP := P.isLimitDiagram_comp_functor bg.piData.hlim
  let ap := apexCoefficientMap bp.piData β_p hq_gP hgP
  let ag := apexCoefficientMap bg.piData β_g bg.piData.hq bg.piData.hlim
  have hGeo := gerbeBanding_slicePullback_aux_apexCoefficientMap φ hqg hlg hg₁ hg₂ bg
    A P.functor hφ a ha hqp hlp hp₁ hp₂ bg.piData.hq bg.piData.hlim hgP
  change eqToHom (congrArg HomotopyCategory.mk hapex) ≫ ap =
    homotopyCategoryMap P.functor ag ≫ a.hom at hGeo
  have hc : c_g.hom ≫ ap = apexCoefficientMap bp.piData β_p (sphereCotensorArrowCone_base_one hQ) hl₁ :=
    limitConeApexIso_comp_apexCoefficientMap bp.piData β_p (sphereCotensorArrowCone_base_one hQ) hl₁ hq_gP hgP
  have hp' : ap = eqToHom (congrArg HomotopyCategory.mk hapex.symm) ≫ homotopyCategoryMap P.functor ag ≫ a.hom :=
    (eqToIso (congrArg HomotopyCategory.mk hapex)).eq_inv_comp.mpr hGeo
  have hp : apexCoefficientMap bp.piData β_p (sphereCotensorArrowCone_base_one hQ) hl₁ =
      c_g.hom ≫ eqToHom (congrArg HomotopyCategory.mk hapex.symm) ≫
        homotopyCategoryMap P.functor ag ≫ a.hom := by
    rw [← hc, hp']
  have hconn := (isGerbe_unbandedGerbeSliceVertex hX f).isNConnectiveObject.mono
    (show ((1 : WithTop ℕ) : WithBot (WithTop ℕ)) ≤ (((m + 1 : ℕ) : WithTop ℕ) : WithBot (WithTop ℕ)) by
      exact WithBot.coe_le_coe.2 (WithTop.coe_le_coe.2 (show (1 : ℕ) ≤ m + 1 by omega)))
  let e := gerbeEdgeSliceEdge s P
  obtain ⟨P_e⟩ := nonempty_slicePullback
    (isInfinityTopos_simplicialOvercategory hX S).connectivityAmbient.isCartesianFibration e
  have h := existsUnique_fixedBandSliceEnd (isInfinityTopos_simplicialOvercategory hX S) hconn A
    hqf hlf hf₁ hf₂ hqp hlp hp₁ hp₂ bf bp (homMk e) rfl P_e hQ hlQ hl₀ hl₁ r hrAdj adj
  dsimp only at h
  change ∃! υ : HomotopyCategory.mk A.val ⟶ HomotopyCategory.mk A.val,
    (_ ≫ υ = homMk (sphereCotensorApexEdge Q) ≫
      apexCoefficientMap bp.piData β_p (sphereCotensorArrowCone_base_one hQ) hl₁) ∧ _ at h
  rw [hp] at h
  exact h

end HigherToposTheory.RelativeBandFunctor
