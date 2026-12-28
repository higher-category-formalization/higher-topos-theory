module

import all HigherToposTheory.Chapter6.HomotopyGroupMapLaws
import all HigherToposTheory.Chapter7.BandedGerbeCompatibility
import all HigherToposTheory.Chapter7.RelativeBandFunctor
import all HigherToposTheory.Chapter7.RelativeBandFunctor.Descent
import all HigherToposTheory.Chapter7.RelativeBandFunctor.DescentBaseChange
import all HigherToposTheory.Chapter7.RelativeBandFunctor.Markings
import all HigherToposTheory.Chapter7.RelativeBandFunctor.GerbeMarkings
public import HigherToposTheory.Chapter7.RelativeBandFunctor.GerbeMarkings

/-! # Recovering the gerbe banding from a marking of its descended band -/

open CategoryTheory Limits MonoidalCategory Opposite SSet
open HigherToposTheory.BandedGerbeCompatibility HigherToposTheory.GerbeCohomologyClassification
open LeanFormalizations.Quasicategories (boundaryLastVertex)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod MonObj

universe u

namespace HigherToposTheory.RelativeBandFunctor

noncomputable section


set_option backward.isDefEq.respectTransparency false in
private theorem sphereGroupPresentationIso_self_hom {C : SSet.{u + 1}} [C.Quasicategory]
    {hC : IsInfinityTopos.{u, u + 1} C} {m : ℕ} {y : C _⦋0⦌}
    (D : SphereHomotopyGroupData hC m y) :
    (sphereGroupPresentationIso D D).hom = 𝟙 _ := by
  let : (sliceAt C y).Quasicategory := quasicategory_simplicialOvercategory _
  let K := (∂Δ[m + 1 + 1] : SSet.{u + 1})
  let : (simplicialOvercategory (SSet.const y : K ⟶ C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let T := ((isTruncatedObject_neg_two_iff_isHFinal _).1
    ((isTruncatedObject_neg_two_iff_isFinal _).2
      (isFinal_coneSliceVertex D.hlim D.hq))).isTerminal_homotopyCategory.some
  have hLim : (limitConeIso D.hq D.hlim D.hq D.hlim).hom = 𝟙 _ := T.hom_ext _ _
  have hCot : (cotensorComparisonIso D.hq D.hlim D.hq D.hlim (boundaryLastVertex (m + 1))).hom =
      𝟙 _ := by
    simp only [cotensorComparisonIso, Iso.trans_hom, eqToIso.hom, homotopyCategoryMapIso, hLim,
      homotopyCategoryMap_id_law, Category.id_comp, eqToHom_trans, eqToHom_refl]
  have hTrunc := homMk_comp_sphereGroupPresentationIso D D
  rw [D.homMk_transportedTruncation, hCot, Category.id_comp] at hTrunc
  apply (((isLocalizationMorphism_zero_iff_bijective D.τ).1 D.hτ).2 D.t D.isTruncatedObject).injective
  exact hTrunc.trans (Category.comp_id _).symm

section

variable {X : SSet.{u + 1}} [X.Quasicategory]
  {hX : IsInfinityTopos.{u, u + 1} X} {m : ℕ}
  {f : (unbandedGerbes X (m + 2) : SSet.{u + 1}) _⦋0⦌}
  (D : GerbeBandDescentData hX m f)

variable [((sliceAt X D.band.base)).Quasicategory]
  {A : (truncatedObjects 0 (sliceAt X D.band.base) : SSet.{u + 1}) _⦋0⦌}
  {q : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ (sliceAt X D.band.base)}
  (hq : simplicialJoinInr _ _ ≫ q = coprod.desc (SSet.const (unbandedGerbeSliceVertex f)) (SSet.const A.val))
  (hl : IsLimitDiagram q)
  {p₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ q)) (unbandedGerbeSliceVertex f)}
  {p₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ q)) A.val}
  (h₁ : SSet.yonedaEquiv.symm p₁.edge = (simplicialJoinStdIso 0 0).inv ≫
    simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ q)
  (h₂ : SSet.yonedaEquiv.symm p₂.edge = (simplicialJoinStdIso 0 0).inv ≫
    simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ q)

variable
  (G : letI := sliceHomotopyCart hX D.band.base; GrpObj (HomotopyCategory.mk A.val))
  (β : HomotopyCategory.mk D.band.sliceVertex ≅ HomotopyCategory.mk A.val)
  (hβ : letI := sliceHomotopyCart hX D.band.base
    @IsMonHom _ _ _ _ _ D.band.sliceGrpObj.toMonObj G.toMonObj β.hom)

set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
/-- A marking of the descended band gives a banding on the chosen sphere
presentation in the actual gerbe slice. -/
public def GerbeBandDescentData.bandingOfMarking :
    letI := sliceHomotopyCart hX D.band.base
    letI := G
    GerbeBanding (isInfinityTopos_simplicialOvercategory hX D.band.base) (m + 1)
      (unbandedGerbeSliceVertex f) A hq hl h₁ h₂ := by
  let := sliceHomotopyCart hX D.band.base
  let : GrpObj (HomotopyCategory.mk A.val) := G
  let := D.piData.cartSlice
  let R := SSet.mapHomotopyCategory D.r
  let : PreservesLimits R := D.adj.rightAdjoint_preservesLimits
  let : R.Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
  let e := sliceRightAdjointConstantIso hq hl h₁ h₂ D.adj
  let mA := D.band.sliceGrpObj.toMonObj
  let mRA := @Functor.monObjObj _ _ _ _ _ _ R _ _ mA
  let mRB := @Functor.monObjObj _ _ _ _ _ _ R _ _ G.toMonObj
  let mP := (constantSliceGrpObj hq hl h₁ h₂).toMonObj
  let mπ := D.grpObj.toMonObj
  refine ⟨D.piData, D.δ.symm ≪≫ R.mapIso β ≪≫ e, ?_⟩
  change @IsMonHom _ _ _ _ _ mπ mP (D.δ.inv ≫ R.map β.hom ≫ e.hom)
  have hδ : @IsMonHom _ _ _ _ _ mπ mRA D.δ.inv :=
    @isMonHom_inv_of_iso _ _ _ _ _ mRA mπ D.δ D.hδ_mon
  have hRβ : @IsMonHom _ _ _ _ _ mRA mRB (R.map β.hom) :=
    @Functor.map.instIsMonHom _ _ _ _ _ _ R _ _ _ mA G.toMonObj _ hβ
  have he : @IsMonHom _ _ _ _ _ mRB mP e.hom :=
    isMonHom_sliceRightAdjointConstantIso hq hl h₁ h₂ D.adj
  exact @isMonHom_comp' _ _ _ _ _ _ mπ mRA mP _ _ hδ
    (@isMonHom_comp' _ _ _ _ _ _ mRA mRB mP _ _ hRβ he)

/-- The recovered banding uses the sphere presentation of the descent data. -/
public theorem GerbeBandDescentData.bandingOfMarking_piData :
    letI := sliceHomotopyCart hX D.band.base
    letI := G
    (D.bandingOfMarking hq hl h₁ h₂ G β hβ).piData = D.piData := by
  rfl

set_option maxHeartbeats 900000 in
set_option backward.isDefEq.respectTransparency false in
/-- Descending the recovered banding returns the original marking. -/
public theorem GerbeBandDescentData.markingOfBanding_bandingOfMarking :
    letI := sliceHomotopyCart hX D.band.base
    letI := G
    D.markingOfBanding hq hl h₁ h₂ (D.bandingOfMarking hq hl h₁ h₂ G β hβ) = β := by
  let := sliceHomotopyCart hX D.band.base
  let := G
  let R := SSet.mapHomotopyCategory D.r
  let hA : IsTruncatedObject 0 A.val := (mem_fullSubcategory_obj_zero _ _).1 A.property
  let e := sliceRightAdjointConstantIso hq hl h₁ h₂ D.adj
  let c := sphereGroupPresentationIso D.piData D.piData
  let q := c ≪≫ (D.δ.symm ≪≫ R.mapIso β ≪≫ e) ≪≫ e.symm
  apply Iso.ext
  apply (D.bijective_map_r D.band.isTruncatedObject_sliceVertex hA).injective
  change R.map (D.descendMarking hA q).hom = R.map β.hom
  rw [D.map_descendMarking_hom hA q]
  have hc : c.hom = 𝟙 _ := sphereGroupPresentationIso_self_hom D.piData
  simp only [q, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, hc,
    Category.assoc, e.hom_inv_id]
  change D.δ.hom ≫ 𝟙 (HomotopyCategory.mk D.t) ≫ D.δ.inv ≫ R.map β.hom ≫ 𝟙 _ = _
  rw [Category.id_comp, Category.comp_id, D.δ.hom_inv_id_assoc]

end

end

end HigherToposTheory.RelativeBandFunctor
