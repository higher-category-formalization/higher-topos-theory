module

import all HigherToposTheory.Chapter7.RelativeBandFunctor.ConstantMarkConstruction
import all HigherToposTheory.Chapter7.RelativeBandFunctor.FinalBandCoefficientGroup
import all HigherToposTheory.Chapter7.RelativeBandFunctor.FinalSliceConstantIso
import all HigherToposTheory.Chapter7.RelativeBandFunctor.GerbeMarkingGroup
import all HigherToposTheory.Chapter7.BandedGerbeBaseChange
import HigherToposTheory.Chapter7.BandedGerbeLemma

/-! # The fixed marking attached to the actual gerbe banding -/

open CategoryTheory Limits Opposite SSet
open HigherToposTheory.BandedGerbeBaseChange HigherToposTheory.BandedGerbeCompatibility
open HigherToposTheory.BandedGerbeLemma
open HigherToposTheory.BandedGerbeSliceDescent HigherToposTheory.GerbeCohomologyClassification
open LeanFormalizations.Quasicategories (IsFinal)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory.RelativeBandFunctor

noncomputable section

set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
private theorem exists_canonicalFixedMark
    {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X)
    [CartesianMonoidalCategory X.HomotopyCategory]
    [CartesianMonoidalCategory (discreteObjectsCategory X)] [BraidedCategory (discreteObjectsCategory X)]
    {t : X _⦋0⦌} (ht : IsFinal X t) (A : CommGrp (discreteObjectsCategory X))
    (A₀ : (truncatedObjects 0 X : SSet.{u + 1}) _⦋0⦌) (i₀ : A.X ≅ HomotopyCategory.mk A₀)
    (m : ℕ) (f : (unbandedGerbes X (m + 2) : SSet.{u + 1}) _⦋0⦌) :
    let D := gerbeBandDescentData hX m f
    let S := D.band.base
    let c := finalBandObject hX ht A
    letI : PreservesFiniteProducts (discreteObjectsInclusion X) :=
      preservesFiniteProducts_discreteObjectsInclusion hX.connectivityAmbient.admitsFiniteColimits_op
    letI : (discreteObjectsInclusion X).Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
    letI : GrpObj ((discreteObjectsInclusion X).obj A.X) := (discreteObjectsInclusion X).grpObjObj
    letI : GrpObj (HomotopyCategory.mk A₀.val) := grpObjOfDiscreteIso hX A₀ A.toGrp i₀
    let η := bandToSource_finalBandIso hX ht A ≪≫ (discreteObjectsInclusion X).mapIso i₀
    letI := sliceHomotopyCart hX S
    letI : (sliceAt X S).Quasicategory := quasicategory_simplicialOvercategory _
    ∀ (bang : Edge S t)
      (_P : SlicePullback (SSet.const S) (SSet.const t) (SSet.yonedaEquiv.symm bang.edge))
      {qS qt : simplicialJoin (Δ[0] : SSet.{u + 1}) twoPoints ⟶ X}
      (hqS : simplicialJoinInr _ _ ≫ qS = coprod.desc (SSet.const S) (SSet.const A₀.val))
      (hlS : IsLimitDiagram qS)
      {pS : Edge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ qS)) S}
      {rS : Edge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ qS)) A₀.val}
      (hpS : SSet.yonedaEquiv.symm pS.edge = (simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qS)
      (hrS : SSet.yonedaEquiv.symm rS.edge = (simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qS)
      (_hqt : simplicialJoinInr _ _ ≫ qt = coprod.desc (SSet.const t) (SSet.const A₀.val))
      (_hlt : IsLimitDiagram qt)
      {pt : Edge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ qt)) t}
      {rt : Edge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ qt)) A₀.val}
      (_hpt : SSet.yonedaEquiv.symm pt.edge = (simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qt)
      (_hrt : SSet.yonedaEquiv.symm rt.edge = (simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qt)
      (hTr : IsTruncatedObject 0 (overcategoryVertex pS)),
    let B : (truncatedObjects 0 (sliceAt X S) : SSet.{u + 1}) _⦋0⦌ :=
      ⟨overcategoryVertex pS, (mem_fullSubcategory_obj_zero _ _).2 hTr⟩
    letI : GrpObj (HomotopyCategory.mk B.val) := constantSliceGrpObj hqS hlS hpS hrS
    ∀ {q : simplicialJoin (Δ[0] : SSet.{u + 1}) twoPoints ⟶ sliceAt X S}
      (hq : simplicialJoinInr _ _ ≫ q =
        coprod.desc (SSet.const (unbandedGerbeSliceVertex f)) (SSet.const B.val))
      (hl : IsLimitDiagram q)
      {p : Edge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ q)) (unbandedGerbeSliceVertex f)}
      {r : Edge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ q)) B.val}
      (hp : SSet.yonedaEquiv.symm p.edge = (simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ q)
      (hr : SSet.yonedaEquiv.symm r.edge = (simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ q)
      (bnd : GerbeBanding (isInfinityTopos_simplicialOvercategory hX S) (m + 1)
        (unbandedGerbeSliceVertex f) B hq hl hp hr),
      ∃! μ : D.band ⟶ c,
        eqToHom (bandToSource_obj D.band).symm ≫ (bandToSource hX).map μ ≫ η.hom =
          homotopyCategoryMap (simplicialOvercategoryProjection (SSet.const S))
            (D.markingOfBanding hq hl hp hr bnd).hom ≫ sliceCoefficientProjection pS rS := by
  intro D S c η bang P qS qt hqS hlS pS rS hpS hrS hqt hlt pt rt hpt hrt hTr B
    q hq hl p r hp hr bnd
  let : (sliceAt X S).Quasicategory := quasicategory_simplicialOvercategory _
  let : (sliceAt X t).Quasicategory := quasicategory_simplicialOvercategory _
  let := sliceHomotopyCart hX S
  let := sliceHomotopyCart hX t
  let := sliceHomotopyCart hX c.base
  let : PreservesFiniteProducts (discreteObjectsInclusion X) :=
    preservesFiniteProducts_discreteObjectsInclusion hX.connectivityAmbient.admitsFiniteColimits_op
  let : (discreteObjectsInclusion X).Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
  let : GrpObj ((discreteObjectsInclusion X).obj A.X) := (discreteObjectsInclusion X).grpObjObj
  let : GrpObj (HomotopyCategory.mk A₀.val) := grpObjOfDiscreteIso hX A₀ A.toGrp i₀
  let : GrpObj (HomotopyCategory.mk B.val) := constantSliceGrpObj hqS hlS hpS hrS
  let J := SSet.mapHomotopyCategory
    (simplicialOvercategoryProjection (SSet.const t : (Δ[0] : SSet.{u + 1}) ⟶ X))
  let : J.IsEquivalence :=
    (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
      (finalProjection_categorical ht)).isEquivalence_mapHomotopyCategory
  let : PreservesFiniteProducts J := inferInstance
  let : J.Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
  let C := HomotopyCategory.mk c.sliceVertex
  let : GrpObj C := c.sliceGrpObj
  let η' : J.obj C ≅ HomotopyCategory.mk A₀.val :=
    (eqToIso (bandToSource_obj c).symm) ≪≫ η
  have hη₀ := isMonHom_finalBandCoefficientIso hX ht A
  have hη₁ := isMonHom_grpObjOfDiscreteIso hX A₀ A.toGrp i₀
  have hη : @IsMonHom _ _ _ _ _ (J.monObjObj C) (grpObjOfDiscreteIso hX A₀ A.toGrp i₀).toMonObj η'.hom := by
    simpa only [η', η, Iso.trans_hom, eqToIso.hom, Category.assoc, Functor.mapIso_hom] using
      (@isMonHom_comp' _ _ _ _ _ _ (J.monObjObj C) _ _ _ _ hη₀ hη₁)
  obtain ⟨i, hi, hProj⟩ := exists_finalSliceConstantIso hX ht hqt hlt hpt hrt η' c.sliceGrpObj hη
  let F := SSet.mapHomotopyCategory P.functor
  let : PreservesFiniteProducts F := preservesFiniteProducts_slicePullbackFunctor hX P
  let : F.Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
  let θ := pullbackConstantSliceIso hX P hqt hlt hpt hrt hqS hlS hpS hrS
  have hθIso : IsIso (pullbackConstantSliceMap P pt rt hqS hlS hpS hrS) := θ.isIso_hom
  let β := D.markingOfBanding hq hl hp hr bnd
  let m₀ := D.band.sliceGrpObj.toMonObj
  let m₁ := (constantSliceGrpObj hqS hlS hpS hrS).toMonObj
  let m₂ := @Functor.monObjObj _ _ _ _ _ _ F _
    (HomotopyCategory.mk (overcategoryVertex pt)) (constantSliceGrpObj hqt hlt hpt hrt).toMonObj
  let m₃ := @Functor.monObjObj _ _ _ _ _ _ F _ C c.sliceGrpObj.toMonObj
  have hβ : @IsMonHom _ _ _ _ _ m₀ m₁ β.hom :=
    D.isMonHom_markingOfBanding hq hl hp hr (constantSliceGrpObj hqS hlS hpS hrS) bnd
  have hθ : @IsMonHom _ _ _ _ _ m₂ m₁ θ.hom :=
    isMonHom_pullbackConstantSliceIso hX P hqt hlt hpt hrt hqS hlS hpS hrS
  have hiMap : @IsMonHom _ _ _ _ _ m₃ m₂ (F.mapIso i).hom :=
    @Functor.map.instIsMonHom _ _ _ _ _ _ F _ _ _ c.sliceGrpObj.toMonObj
      (constantSliceGrpObj hqt hlt hpt hrt).toMonObj _ hi
  obtain ⟨μ, hμ⟩ := exists_bandMark_of_constantSlice D.band c bang P η hqS hlS hpS hrS pt rt i
    hProj β hθIso
    (@isMonHom_comp' _ _ _ _ _ _ m₀ m₁ m₃ _ _ hβ
      (@isMonHom_comp' _ _ _ _ _ _ m₁ m₂ m₃ _ _
        (@isMonHom_inv_of_iso _ _ _ _ _ m₂ m₁ θ hθ)
        (@isMonHom_inv_of_iso _ _ _ _ _ m₃ m₂ (F.mapIso i) hiMap)))
  refine ⟨μ, hμ, ?_⟩
  intro ν hν
  apply bandToSource_map_injective_of_final (a := D.band) (b := c) ht
  apply (cancel_mono η.hom).1
  apply (cancel_epi (eqToHom (bandToSource_obj D.band).symm)).1
  exact hν.trans hμ.symm

end

end HigherToposTheory.RelativeBandFunctor
