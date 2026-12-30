module

import all HigherToposTheory.Chapter7.BandedGerbeArrowInvariance
import all HigherToposTheory.Chapter7.BandedGerbeBaseChange
import all HigherToposTheory.Chapter7.RelativeBandFunctor.BandIdentityProjection
import all HigherToposTheory.Chapter7.RelativeBandFunctor.ConeBaseChange
import all HigherToposTheory.Chapter7.RelativeBandFunctor.ApexCoefficientMap

/-! # Geometric inverse image on the projected banding -/

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory.BandedGerbeCompatibility HigherToposTheory.BandedGerbeBaseChange
open HigherToposTheory.BandedGerbeArrowInvariance
open LeanFormalizations.Quasicategories (boundaryLastVertex)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod MonObj

universe u

namespace HigherToposTheory.RelativeBandFunctor

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The actual inverse-image banding commutes with the coefficient projection from
any chosen sphere limit cone. -/
private theorem gerbeBanding_inverseImage_transported_projection {X' Y' : SSet.{u + 1}}
    [X'.Quasicategory] [Y'.Quasicategory]
    [CartesianMonoidalCategory X'.HomotopyCategory] [CartesianMonoidalCategory Y'.HomotopyCategory]
    (φ : GeometricMorphism.{u, u + 1} X' Y') {m : ℕ} {y : Y' _⦋0⦌}
    {A : (truncatedObjects 0 Y' : SSet.{u + 1}) _⦋0⦌} [GrpObj (HomotopyCategory.mk A.val)]
    {qy : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ Y'}
    (hqy : simplicialJoinInr _ _ ≫ qy = coprod.desc (SSet.const y) (SSet.const A.val))
    (hlimy : IsLimitDiagram qy)
    {πy₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qy)) y}
    {πy₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qy)) A.val}
    (hy₁ : SSet.yonedaEquiv.symm πy₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qy)
    (hy₂ : SSet.yonedaEquiv.symm πy₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qy)
    (bandy : GerbeBanding φ.targetTopos m y A hqy hlimy hy₁ hy₂)
    (A' : (truncatedObjects 0 X' : SSet.{u + 1}) _⦋0⦌) [GrpObj (HomotopyCategory.mk A'.val)]
    (eA : (SSet.mapHomotopyCategory φ.inverseImage).obj (HomotopyCategory.mk A.val) ≅
      HomotopyCategory.mk A'.val)
    (heA : letI : PreservesFiniteProducts (SSet.mapHomotopyCategory φ.inverseImage) :=
        preservesFiniteProducts_inverseImage φ
      letI : (SSet.mapHomotopyCategory φ.inverseImage).Monoidal :=
        Functor.Monoidal.ofChosenFiniteProducts _
      letI := (SSet.mapHomotopyCategory φ.inverseImage).grpObjObj (G := HomotopyCategory.mk A.val)
      IsMonHom eA.hom)
    {qx : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X'}
    (hqx : simplicialJoinInr _ _ ≫ qx =
      coprod.desc (SSet.const (φ.inverseImage.app (op ⦋0⦌) y)) (SSet.const A'.val))
    (hlimx : IsLimitDiagram qx)
    {πx₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qx))
      (φ.inverseImage.app (op ⦋0⦌) y)}
    {πx₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qx)) A'.val}
    (hx₁ : SSet.yonedaEquiv.symm πx₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qx)
    (hx₂ : SSet.yonedaEquiv.symm πx₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qx)
    [cartSliceX : CartesianMonoidalCategory
      (simplicialOvercategory (SSet.const (φ.inverseImage.app (op ⦋0⦌) y) :
        (Δ[0] : SSet.{u + 1}) ⟶ X')).HomotopyCategory]
    {r : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[m + 1 + 1] : SSet.{u + 1}) ⟶ Y'}
    (hr : simplicialJoinInr _ _ ≫ r = SSet.const y) (hlr : IsLimitDiagram r) :
    let F := φ.inverseImage
    let x := F.app (op ⦋0⦌) y
    let J_y := SSet.mapHomotopyCategory (simplicialOvercategoryProjection
      (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ Y'))
    let J_x := SSet.mapHomotopyCategory (simplicialOvercategoryProjection
      (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X'))
    let bandx := gerbeBanding_inverseImage φ hqy hlimy hy₁ hy₂ bandy A' eA heA hqx hlimx hx₁ hx₂
      (cartSliceX := cartSliceX)
    have hrF : simplicialJoinInr _ _ ≫ (r ≫ F) = SSet.const x := by
      rw [← Category.assoc, hr, SSet.const_comp]
    let hlrF := φ.leftExact.isLimitDiagram_postcomp
      (by infer_instance : (∂Δ[m + 1 + 1] : SSet.{u + 1}).Finite) hlr
    let k := boundaryLastVertex (m + 1)
    let d_y := projection_cotensorEvaluation_eq_limitConeApex r hr k
    let d_x := projection_cotensorEvaluation_eq_limitConeApex (r ≫ F) hrF k
    have hF : F.app (op ⦋0⦌) (limitConeApex r) = limitConeApex (r ≫ F) :=
      (SSet.yonedaEquiv_comp _ F).symm.trans (congrArg SSet.yonedaEquiv (Category.assoc _ _ _))
    eqToHom (congrArg HomotopyCategory.mk hF) ≫
      eqToHom (congrArg HomotopyCategory.mk d_x.symm) ≫
      J_x.map (homMk (bandx.piData.transportedTruncation hrF hlrF) ≫ bandx.iso.hom) ≫
      eqToHom (congrArg HomotopyCategory.mk
        (simplicialOvercategoryProjection_overcategoryVertex πx₁)) ≫ homMk πx₂ =
      homotopyCategoryMap F
        (eqToHom (congrArg HomotopyCategory.mk d_y.symm) ≫
          J_y.map (homMk (bandy.piData.transportedTruncation hr hlr) ≫ bandy.iso.hom) ≫
          eqToHom (congrArg HomotopyCategory.mk
            (simplicialOvercategoryProjection_overcategoryVertex πy₁)) ≫ homMk πy₂) ≫ eA.hom := by
  intro F x J_y J_x bandx hrF hlrF k d_y d_x hF
  let MF := SSet.mapHomotopyCategory F
  let d_y0 := projection_cotensorEvaluation_eq_limitConeApex bandy.piData.q bandy.piData.hq k
  let d_x0 := projection_cotensorEvaluation_eq_limitConeApex bandx.piData.q bandx.piData.hq k
  let a_y := eqToHom (congrArg HomotopyCategory.mk
    (simplicialOvercategoryProjection_overcategoryVertex πy₁)) ≫ homMk πy₂
  let a_x := eqToHom (congrArg HomotopyCategory.mk
    (simplicialOvercategoryProjection_overcategoryVertex πx₁)) ≫ homMk πx₂
  let p_y0 := eqToHom (congrArg HomotopyCategory.mk d_y0.symm) ≫
    J_y.map (homMk bandy.piData.τ) ≫ J_y.map bandy.iso.hom ≫ a_y
  let p_x0 := eqToHom (congrArg HomotopyCategory.mk d_x0.symm) ≫
    J_x.map (homMk bandx.piData.τ) ≫ J_x.map bandx.iso.hom ≫ a_x
  let i_y := (limitConeApexIso hr hlr bandy.piData.hq bandy.piData.hlim).hom
  let i_x := (limitConeApexIso hrF hlrF bandx.piData.hq bandx.piData.hlim).hom
  have hPy : eqToHom (congrArg HomotopyCategory.mk d_y.symm) ≫
      J_y.map (homMk (bandy.piData.transportedTruncation hr hlr) ≫ bandy.iso.hom) ≫ a_y =
      i_y ≫ p_y0 := by
    have hτ := map_sphereTransportedTruncation bandy.piData hr hlr
    change J_y.map (homMk (bandy.piData.transportedTruncation hr hlr)) = _ at hτ
    simp only [J_y.map_comp, hτ, i_y, p_y0, Category.assoc, eqToHom_trans_assoc,
      eqToHom_refl, Category.id_comp]
    rfl
  have hPx : eqToHom (congrArg HomotopyCategory.mk d_x.symm) ≫
      J_x.map (homMk (bandx.piData.transportedTruncation hrF hlrF) ≫ bandx.iso.hom) ≫ a_x =
      i_x ≫ p_x0 := by
    have hτ := map_sphereTransportedTruncation bandx.piData hrF hlrF
    change J_x.map (homMk (bandx.piData.transportedTruncation hrF hlrF)) = _ at hτ
    simp only [J_x.map_comp, hτ, i_x, p_x0, Category.assoc, eqToHom_trans_assoc,
      eqToHom_refl, Category.id_comp]
    rfl
  obtain ⟨hq_img, -, hGeo⟩ := gerbeBanding_inverseImage_iso_proj φ hqy hlimy hy₁ hy₂ bandy
    A' eA heA hqx hlimx hx₁ hx₂
  have hF0 : F.app (op ⦋0⦌) (limitConeApex bandy.piData.q) = limitConeApex bandx.piData.q :=
    (SSet.yonedaEquiv_comp _ F).symm.trans
      ((congrArg SSet.yonedaEquiv (Category.assoc _ _ _)).trans
        (congrArg (fun q ↦ SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ q)) hq_img.symm))
  have hNaturality : homotopyCategoryMap F i_y ≫ eqToHom (congrArg HomotopyCategory.mk hF0) =
      eqToHom (congrArg HomotopyCategory.mk hF) ≫ i_x :=
    limitConeApexIso_hom_map F hr bandy.piData.hq hlr bandy.piData.hlim hlrF bandx.piData.hlim
  have hP0 : eqToHom (congrArg HomotopyCategory.mk hF0) ≫ p_x0 =
      homotopyCategoryMap F p_y0 ≫ eA.hom := by
    have h := congrArg (fun w ↦ eqToHom (congrArg HomotopyCategory.mk hF0) ≫
      eqToHom (congrArg HomotopyCategory.mk d_x0.symm) ≫ w) hGeo
    simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
      ← homotopyCategoryMap_homMk] at h
    simpa only [p_x0, p_y0, a_x, a_y, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
      Category.id_comp] using! h
  change eqToHom (congrArg HomotopyCategory.mk hF) ≫
    (eqToHom (congrArg HomotopyCategory.mk d_x.symm) ≫
      J_x.map (homMk (bandx.piData.transportedTruncation hrF hlrF) ≫ bandx.iso.hom) ≫ a_x) =
    homotopyCategoryMap F
      (eqToHom (congrArg HomotopyCategory.mk d_y.symm) ≫
        J_y.map (homMk (bandy.piData.transportedTruncation hr hlr) ≫ bandy.iso.hom) ≫ a_y) ≫ eA.hom
  rw [hPy, hPx, ← Category.assoc, ← hNaturality, Category.assoc, hP0,
    homotopyCategoryMap_comp F i_y p_y0, Category.assoc]

set_option maxHeartbeats 850000 in
set_option backward.isDefEq.respectTransparency false in
/-- Geometric inverse image commutes with the apex map of the actual pulled-back banding. -/
private theorem gerbeBanding_inverseImage_apexCoefficientMap {X' Y' : SSet.{u + 1}}
    [X'.Quasicategory] [Y'.Quasicategory]
    [CartesianMonoidalCategory X'.HomotopyCategory] [CartesianMonoidalCategory Y'.HomotopyCategory]
    (φ : GeometricMorphism.{u, u + 1} X' Y') {m : ℕ} {y : Y' _⦋0⦌}
    {A : (truncatedObjects 0 Y' : SSet.{u + 1}) _⦋0⦌} [GrpObj (HomotopyCategory.mk A.val)]
    {qy : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ Y'}
    (hqy : simplicialJoinInr _ _ ≫ qy = coprod.desc (SSet.const y) (SSet.const A.val))
    (hlimy : IsLimitDiagram qy)
    {πy₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qy)) y}
    {πy₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qy)) A.val}
    (hy₁ : SSet.yonedaEquiv.symm πy₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qy)
    (hy₂ : SSet.yonedaEquiv.symm πy₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qy)
    (bandy : GerbeBanding φ.targetTopos m y A hqy hlimy hy₁ hy₂)
    (A' : (truncatedObjects 0 X' : SSet.{u + 1}) _⦋0⦌) [GrpObj (HomotopyCategory.mk A'.val)]
    (eA : (SSet.mapHomotopyCategory φ.inverseImage).obj (HomotopyCategory.mk A.val) ≅
      HomotopyCategory.mk A'.val)
    (heA : letI : PreservesFiniteProducts (SSet.mapHomotopyCategory φ.inverseImage) :=
        preservesFiniteProducts_inverseImage φ
      letI : (SSet.mapHomotopyCategory φ.inverseImage).Monoidal :=
        Functor.Monoidal.ofChosenFiniteProducts _
      letI := (SSet.mapHomotopyCategory φ.inverseImage).grpObjObj (G := HomotopyCategory.mk A.val)
      IsMonHom eA.hom)
    {qx : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X'}
    (hqx : simplicialJoinInr _ _ ≫ qx =
      coprod.desc (SSet.const (φ.inverseImage.app (op ⦋0⦌) y)) (SSet.const A'.val))
    (hlimx : IsLimitDiagram qx)
    {πx₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qx))
      (φ.inverseImage.app (op ⦋0⦌) y)}
    {πx₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qx)) A'.val}
    (hx₁ : SSet.yonedaEquiv.symm πx₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qx)
    (hx₂ : SSet.yonedaEquiv.symm πx₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qx)
    [cartSliceX : CartesianMonoidalCategory
      (simplicialOvercategory (SSet.const (φ.inverseImage.app (op ⦋0⦌) y) :
        (Δ[0] : SSet.{u + 1}) ⟶ X')).HomotopyCategory]
    {r : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[m + 1 + 1] : SSet.{u + 1}) ⟶ Y'}
    (hr : simplicialJoinInr _ _ ≫ r = SSet.const y) (hlr : IsLimitDiagram r) :
    let F := φ.inverseImage
    let x := F.app (op ⦋0⦌) y
    let J_y := SSet.mapHomotopyCategory (simplicialOvercategoryProjection
      (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ Y'))
    let J_x := SSet.mapHomotopyCategory (simplicialOvercategoryProjection
      (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X'))
    let bandx := gerbeBanding_inverseImage φ hqy hlimy hy₁ hy₂ bandy A' eA heA hqx hlimx hx₁ hx₂
      (cartSliceX := cartSliceX)
    have hrF : simplicialJoinInr _ _ ≫ (r ≫ F) = SSet.const x := by
      rw [← Category.assoc, hr, SSet.const_comp]
    let hlrF := φ.leftExact.isLimitDiagram_postcomp
      (by infer_instance : (∂Δ[m + 1 + 1] : SSet.{u + 1}).Finite) hlr
    let β_y := J_y.map bandy.iso.hom ≫ eqToHom (congrArg HomotopyCategory.mk
      (simplicialOvercategoryProjection_overcategoryVertex πy₁)) ≫ homMk πy₂
    let β_x := J_x.map bandx.iso.hom ≫ eqToHom (congrArg HomotopyCategory.mk
      (simplicialOvercategoryProjection_overcategoryVertex πx₁)) ≫ homMk πx₂
    have hF : F.app (op ⦋0⦌) (limitConeApex r) = limitConeApex (r ≫ F) :=
      (SSet.yonedaEquiv_comp _ F).symm.trans (congrArg SSet.yonedaEquiv (Category.assoc _ _ _))
    eqToHom (congrArg HomotopyCategory.mk hF) ≫ apexCoefficientMap bandx.piData β_x hrF hlrF =
      homotopyCategoryMap F (apexCoefficientMap bandy.piData β_y hr hlr) ≫ eA.hom := by
  intro F x J_y J_x bandx hrF hlrF β_y β_x hF
  let k := boundaryLastVertex (m + 1)
  let d_y := projection_cotensorEvaluation_eq_limitConeApex r hr k
  let d_x := projection_cotensorEvaluation_eq_limitConeApex (r ≫ F) hrF k
  let p_y := eqToHom (congrArg HomotopyCategory.mk
    (simplicialOvercategoryProjection_overcategoryVertex πy₁)) ≫ homMk πy₂
  let p_x := eqToHom (congrArg HomotopyCategory.mk
    (simplicialOvercategoryProjection_overcategoryVertex πx₁)) ≫ homMk πx₂
  have hY : J_y.map (homMk (bandy.piData.transportedTruncation hr hlr) ≫ bandy.iso.hom) ≫ p_y =
      eqToHom (congrArg HomotopyCategory.mk d_y) ≫ apexCoefficientMap bandy.piData β_y hr hlr := by
    rw [J_y.map_comp, Category.assoc]
    exact (apexCoefficientMap_eq_projectedTruncation bandy.piData β_y hr hlr).symm
  have hX : J_x.map (homMk (bandx.piData.transportedTruncation hrF hlrF) ≫ bandx.iso.hom) ≫ p_x =
      eqToHom (congrArg HomotopyCategory.mk d_x) ≫ apexCoefficientMap bandx.piData β_x hrF hlrF := by
    rw [J_x.map_comp, Category.assoc]
    exact (apexCoefficientMap_eq_projectedTruncation bandx.piData β_x hrF hlrF).symm
  have h := gerbeBanding_inverseImage_transported_projection φ hqy hlimy hy₁ hy₂ bandy
    A' eA heA hqx hlimx hx₁ hx₂ hr hlr
  change eqToHom (congrArg HomotopyCategory.mk hF) ≫
    eqToHom (congrArg HomotopyCategory.mk d_x.symm) ≫
    (J_x.map (homMk (bandx.piData.transportedTruncation hrF hlrF) ≫ bandx.iso.hom) ≫ p_x) =
    homotopyCategoryMap F (eqToHom (congrArg HomotopyCategory.mk d_y.symm) ≫
    (J_y.map (homMk (bandy.piData.transportedTruncation hr hlr) ≫ bandy.iso.hom) ≫ p_y)) ≫ eA.hom at h
  rw [hX, hY] at h
  simpa only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp] using! h

set_option maxHeartbeats 850000 in
set_option backward.isDefEq.respectTransparency false in
/-- The geometric coefficient formula applies to the very banding used by the
slice pullback, with its chosen inverse image. -/
private theorem gerbeBanding_slicePullback_aux_apexCoefficientMap {X' Y' : SSet.{u + 1}}
    [X'.Quasicategory] [Y'.Quasicategory]
    [CartesianMonoidalCategory X'.HomotopyCategory] [CartesianMonoidalCategory Y'.HomotopyCategory]
    (φ : GeometricMorphism.{u, u + 1} X' Y') {m : ℕ} {y : Y' _⦋0⦌}
    {A : (truncatedObjects 0 Y' : SSet.{u + 1}) _⦋0⦌} [GrpObj (HomotopyCategory.mk A.val)]
    {qy : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ Y'}
    (hqy : simplicialJoinInr _ _ ≫ qy = coprod.desc (SSet.const y) (SSet.const A.val))
    (hlimy : IsLimitDiagram qy)
    {πy₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qy)) y}
    {πy₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qy)) A.val}
    (hy₁ : SSet.yonedaEquiv.symm πy₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qy)
    (hy₂ : SSet.yonedaEquiv.symm πy₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qy)
    (bandy : GerbeBanding φ.targetTopos m y A hqy hlimy hy₁ hy₂)
    (A' : (truncatedObjects 0 X' : SSet.{u + 1}) _⦋0⦌) [GrpObj (HomotopyCategory.mk A'.val)]
    (F : Y' ⟶ X') (hF : φ.inverseImage = F)
    (eA : (SSet.mapHomotopyCategory F).obj (HomotopyCategory.mk A.val) ≅ HomotopyCategory.mk A'.val)
    (heA :
      letI : PreservesFiniteProducts (SSet.mapHomotopyCategory F) :=
        hF ▸ preservesFiniteProducts_inverseImage φ
      letI : (SSet.mapHomotopyCategory F).Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
      letI := (SSet.mapHomotopyCategory F).grpObjObj (G := HomotopyCategory.mk A.val)
      IsMonHom eA.hom)
    {qx : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X'}
    (hqx : simplicialJoinInr _ _ ≫ qx =
      coprod.desc (SSet.const (F.app (op ⦋0⦌) y)) (SSet.const A'.val))
    (hlimx : IsLimitDiagram qx)
    {πx₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qx))
      (F.app (op ⦋0⦌) y)}
    {πx₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qx)) A'.val}
    (hx₁ : SSet.yonedaEquiv.symm πx₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qx)
    (hx₂ : SSet.yonedaEquiv.symm πx₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qx)
    [cartSliceX : CartesianMonoidalCategory
      (simplicialOvercategory (SSet.const (F.app (op ⦋0⦌) y) :
        (Δ[0] : SSet.{u + 1}) ⟶ X')).HomotopyCategory]
    {r : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[m + 1 + 1] : SSet.{u + 1}) ⟶ Y'}
    (hr : simplicialJoinInr _ _ ≫ r = SSet.const y) (hlr : IsLimitDiagram r)
    (hlrF : IsLimitDiagram (r ≫ F)) :
    let x := F.app (op ⦋0⦌) y
    let J_y := SSet.mapHomotopyCategory (simplicialOvercategoryProjection
      (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ Y'))
    let J_x := SSet.mapHomotopyCategory (simplicialOvercategoryProjection
      (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X'))
    let bandx := gerbeBanding_slicePullback_aux φ A' A y hqy hlimy hy₁ hy₂ bandy F hF
      eA heA hqx hlimx hx₁ hx₂ (cart := cartSliceX)
    have hrF : simplicialJoinInr _ _ ≫ (r ≫ F) = SSet.const x := by
      rw [← Category.assoc, hr, SSet.const_comp]
    let β_y := J_y.map bandy.iso.hom ≫ eqToHom (congrArg HomotopyCategory.mk
      (simplicialOvercategoryProjection_overcategoryVertex πy₁)) ≫ homMk πy₂
    let β_x := J_x.map bandx.iso.hom ≫ eqToHom (congrArg HomotopyCategory.mk
      (simplicialOvercategoryProjection_overcategoryVertex πx₁)) ≫ homMk πx₂
    have hF : F.app (op ⦋0⦌) (limitConeApex r) = limitConeApex (r ≫ F) :=
      (SSet.yonedaEquiv_comp _ F).symm.trans (congrArg SSet.yonedaEquiv (Category.assoc _ _ _))
    eqToHom (congrArg HomotopyCategory.mk hF) ≫ apexCoefficientMap bandx.piData β_x hrF hlrF =
      homotopyCategoryMap F (apexCoefficientMap bandy.piData β_y hr hlr) ≫ eA.hom := by
  subst hF
  exact gerbeBanding_inverseImage_apexCoefficientMap φ hqy hlimy hy₁ hy₂ bandy
    A' eA heA hqx hlimx hx₁ hx₂ hr hlr

end HigherToposTheory.RelativeBandFunctor
