module

import all HigherToposTheory.Chapter7.RelativeBandFunctor.ApexMarkingProjection
import all HigherToposTheory.Chapter7.RelativeBandFunctor.ApexCoefficientMap
import all HigherToposTheory.Chapter7.RelativeBandFunctor.SliceMarkComparison
import all HigherToposTheory.Chapter7.RelativeBandFunctor.CotensorCoherence
import all HigherToposTheory.Chapter7.BandedGerbeEMAdapter

/-! # Matching the canonical relative marking with the fixed band in the slice -/

open CategoryTheory Limits Opposite SSet
open HigherToposTheory.BandedGerbeCompatibility HigherToposTheory.BandedGerbeEMAdapter
open HigherToposTheory.GerbeCohomologyClassification
open LeanFormalizations.Quasicategories (arrowEndpoint boundaryLastVertex)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory.RelativeBandFunctor

set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The canonical relative marking equation agrees with the fixed-band identity
in the actual pullback slice, given the coefficient projection law for the
geometric inverse image of the target banding. -/
private theorem canonicalMarking_comp_iff_inducedSliceEndOfBanding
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
        (bp : GerbeBanding (isInfinityTopos_simplicialOvercategory hX S) (m + 1) gₛ A hqp hlp hp₁ hp₂)
        (a : (SSet.mapHomotopyCategory P.functor).obj (HomotopyCategory.mk B.val) ⟶ HomotopyCategory.mk A.val),
      let D_f := gerbeBandDescentData hX m f
      let D_g := gerbeBandDescentData hX m g
      let J_g := SSet.mapHomotopyCategory (simplicialOvercategoryProjection
        (SSet.const gᵧ : (Δ[0] : SSet.{u + 1}) ⟶ XY))
      let J_p := SSet.mapHomotopyCategory (simplicialOvercategoryProjection
        (SSet.const gₛ : (Δ[0] : SSet.{u + 1}) ⟶ XS))
      let β_g := J_g.map bg.iso.hom ≫ eqToHom (congrArg HomotopyCategory.mk
        (simplicialOvercategoryProjection_overcategoryVertex pg₁)) ≫ homMk pg₂
      let β_p := J_p.map bp.iso.hom ≫ eqToHom (congrArg HomotopyCategory.mk
        (simplicialOvercategoryProjection_overcategoryVertex pp₁)) ≫ homMk pp₂
      ∀ (_ :
      have hq_gP : simplicialJoinInr _ _ ≫ (D_g.q ≫ P.functor) = SSet.const gₛ := by
        rw [← Category.assoc, D_g.hq, SSet.const_comp]
      have hapex : P.functor.app (op ⦋0⦌) (limitConeApex D_g.q) = limitConeApex (D_g.q ≫ P.functor) :=
        (SSet.yonedaEquiv_comp _ P.functor).symm.trans
          (congrArg SSet.yonedaEquiv (Category.assoc _ _ _))
      eqToHom (congrArg HomotopyCategory.mk hapex) ≫
        apexCoefficientMap bp.piData β_p hq_gP (P.isLimitDiagram_comp_functor D_g.hlim) =
      homotopyCategoryMap P.functor (apexCoefficientMap bg.piData β_g D_g.hq D_g.hlim) ≫ a),
        relativeBandSliceMap hX m s P ≫
            (SSet.mapHomotopyCategory P.functor).map (D_g.markingOfBanding hqg hlg hg₁ hg₂ bg).hom ≫ a =
            (D_f.markingOfBanding hqf hlf hf₁ hf₂ bf).hom ↔
          inducedSliceEndOfBanding (isInfinityTopos_simplicialOvercategory hX S) A hqf hlf hf₁ hf₂
            hqp hlp hp₁ hp₂ bf bp (homMk (gerbeEdgeSliceEdge s P)) = 𝟙 _ := by
  intro S Y XS XY fₛ gᵧ gₛ _ _ _ _ A _ B _
    qf hqf hlf pf₁ pf₂ hf₁ hf₂ qg hqg hlg pg₁ pg₂ hg₁ hg₂ qp hqp hlp pp₁ pp₂ hp₁ hp₂
    bf bg bp a D_f D_g J_g J_p β_g β_p hGeo
  let J_f := SSet.mapHomotopyCategory (simplicialOvercategoryProjection
    (SSet.const fₛ : (Δ[0] : SSet.{u + 1}) ⟶ XS))
  let β_f := J_f.map bf.iso.hom ≫ eqToHom (congrArg HomotopyCategory.mk
    (simplicialOvercategoryProjection_overcategoryVertex pf₁)) ≫ homMk pf₂
  let M := SSet.mapHomotopyCategory P.functor
  let d_f := projection_cotensorEvaluation_eq_limitConeApex D_f.q D_f.hq (boundaryLastVertex (m + 2))
  let d_g := projection_cotensorEvaluation_eq_limitConeApex D_g.q D_g.hq (boundaryLastVertex (m + 2))
  let hq_gP : simplicialJoinInr _ _ ≫ (D_g.q ≫ P.functor) = SSet.const gₛ := by
    rw [← Category.assoc, D_g.hq, SSet.const_comp]
  let hl_gP := P.isLimitDiagram_comp_functor D_g.hlim
  have d_gP : P.functor.app (op ⦋0⦌) (limitConeApex D_g.q) = limitConeApex (D_g.q ≫ P.functor) :=
    (SSet.yonedaEquiv_comp _ P.functor).symm.trans
      (congrArg SSet.yonedaEquiv (Category.assoc _ _ _))
  let d_g_total := (congrArg (fun v ↦ P.functor.app (op ⦋0⦌) v) d_g).trans d_gP
  let a₀ := apexCoefficientMap bf.piData β_f D_f.hq D_f.hlim
  let a₁ := apexCoefficientMap bg.piData β_g D_g.hq D_g.hlim
  let a₁' := apexCoefficientMap bp.piData β_p hq_gP hl_gP
  change eqToHom (congrArg HomotopyCategory.mk d_gP) ≫ a₁' =
    homotopyCategoryMap P.functor a₁ ≫ a at hGeo
  let b_f := (D_f.markingOfBanding hqf hlf hf₁ hf₂ bf).hom
  let b_g := (D_g.markingOfBanding hqg hlg hg₁ hg₂ bg).hom
  have hf := D_f.markingOfBanding_eq_apexCoefficientMap hqf hlf hf₁ hf₂ bf
  have hg := D_g.markingOfBanding_eq_apexCoefficientMap hqg hlg hg₁ hg₂ bg
  change homMk D_f.totalTruncationEdge ≫ b_f = eqToHom (congrArg HomotopyCategory.mk d_f) ≫ a₀ at hf
  change homMk D_g.totalTruncationEdge ≫ b_g = eqToHom (congrArg HomotopyCategory.mk d_g) ≫ a₁ at hg
  have hTarget : eqToHom (congrArg HomotopyCategory.mk d_g_total.symm) ≫
      M.map (homMk D_g.totalTruncationEdge ≫ b_g) ≫ a = a₁' := by
    rw [hg, M.map_comp, Category.assoc]
    change eqToHom (congrArg HomotopyCategory.mk d_g_total.symm) ≫
      homotopyCategoryMap P.functor (eqToHom (congrArg HomotopyCategory.mk d_g)) ≫
      homotopyCategoryMap P.functor a₁ ≫ a = a₁'
    rw [BandedGerbeEMAdapter.homotopyCategoryMap_eqToHom P.functor d_g, eqToHom_trans_assoc]
    change eqToHom (congrArg HomotopyCategory.mk d_gP.symm) ≫
      homotopyCategoryMap P.functor a₁ ≫ a = a₁'
    rw [← hGeo, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  let e := gerbeEdgeSliceEdge s P
  obtain ⟨Q, hQ, hlim, hlim₀, hlim₁⟩ :=
    exists_sphereCotensorArrowCone (isInfinityTopos_simplicialOvercategory hX S) (m + 2) e
  obtain ⟨P_e⟩ := nonempty_slicePullback
    (isInfinityTopos_simplicialOvercategory hX S).connectivityAmbient.isCartesianFibration e
  have hconn := (isGerbe_unbandedGerbeSliceVertex hX f).isNConnectiveObject.mono
    (show ((1 : WithTop ℕ) : WithBot (WithTop ℕ)) ≤ (((m + 2 : ℕ) : WithTop ℕ) : WithBot (WithTop ℕ)) by
      exact WithBot.coe_le_coe.2 (WithTop.coe_le_coe.2 (show (1 : ℕ) ≤ m + 2 by omega)))
  have hA : IsTruncatedObject 0 A.val := (mem_fullSubcategory_obj_zero _ _).1 A.property
  refine (relativeBandSliceMap_preserves_markings_iff_cotensor_projection hX m s P hQ hlim hlim₀ hlim₁
    hA b_f b_g a).trans ?_
  let hq₀ := sphereCotensorArrowCone_base_zero hQ
  let hq₁ := sphereCotensorArrowCone_base_one hQ
  let c_f := limitConeApexIso D_f.hq D_f.hlim hq₀ hlim₀
  let c_g := limitConeApexIso hq₁ hlim₁ hq_gP hl_gP
  let w := homMk (sphereCotensorApexEdge Q)
  change w ≫ c_g.hom ≫ eqToHom (congrArg HomotopyCategory.mk d_g_total.symm) ≫
      M.map (homMk D_g.totalTruncationEdge ≫ b_g) ≫ a =
    c_f.inv ≫ eqToHom (congrArg HomotopyCategory.mk d_f.symm) ≫ homMk D_f.totalTruncationEdge ≫ b_f ↔ _
  have hInv : c_f.inv = (limitConeApexIso hq₀ hlim₀ D_f.hq D_f.hlim).hom := by
    apply (cancel_epi c_f.hom).1
    rw [c_f.hom_inv_id]
    exact ((limitConeApexIso_trans D_f.hq D_f.hlim hq₀ hlim₀ D_f.hq D_f.hlim).trans
      (limitConeApexIso_refl D_f.hq D_f.hlim)).symm
  rw [hTarget, hf, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, hInv]
  have hx : c_g.hom ≫ a₁' = apexCoefficientMap bp.piData β_p hq₁ hlim₁ :=
    limitConeApexIso_comp_apexCoefficientMap bp.piData β_p hq₁ hlim₁ hq_gP hl_gP
  have hy : (limitConeApexIso hq₀ hlim₀ D_f.hq D_f.hlim).hom ≫ a₀ =
      apexCoefficientMap bf.piData β_f hq₀ hlim₀ :=
    limitConeApexIso_comp_apexCoefficientMap bf.piData β_f hq₀ hlim₀ D_f.hq D_f.hlim
  rw [hx, hy]
  exact (inducedSliceEndOfBanding_eq_id_iff_apexCoefficientMap
    (isInfinityTopos_simplicialOvercategory hX S) hconn A hqf hlf hf₁ hf₂ hqp hlp hp₁ hp₂
      bf bp (homMk e) rfl P_e hQ hlim hlim₀ hlim₁).symm

end HigherToposTheory.RelativeBandFunctor
