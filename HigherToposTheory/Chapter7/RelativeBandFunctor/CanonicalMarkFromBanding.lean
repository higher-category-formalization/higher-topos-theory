module

import all HigherToposTheory.Chapter7.RelativeBandFunctor.CanonicalFixedMarkingCoefficients
import all HigherToposTheory.Chapter7.RelativeBandFunctor.FinalConstantProjection
import all HigherToposTheory.Chapter7.RelativeBandFunctor.FinalBandCoefficientGroup
import all HigherToposTheory.Chapter7.RelativeBandFunctor.FinalSliceConstantIso
import all HigherToposTheory.Chapter7.RelativeBandFunctor.GerbeMarkingGroup
import all HigherToposTheory.Chapter7.BandedGerbeBaseChange
import HigherToposTheory.Chapter7.BandedGerbeLemma
import all HigherToposTheory.Chapter7.BandedGerbeCompatibility

/-! # The canonical fixed marking on a prescribed coefficient presentation -/

open CategoryTheory Limits Opposite SSet
open HigherToposTheory.BandedGerbeBaseChange HigherToposTheory.BandedGerbeCompatibility
open HigherToposTheory.BandedGerbeLemma
open HigherToposTheory.BandedGerbeSliceDescent HigherToposTheory.GerbeCohomologyClassification
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory.RelativeBandFunctor

noncomputable section

set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
private theorem exists_canonicalFixedMark_forBanding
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
    ∀ {qS : simplicialJoin (Δ[0] : SSet.{u + 1}) twoPoints ⟶ X}
      (hqS : simplicialJoinInr _ _ ≫ qS = coprod.desc (SSet.const S) (SSet.const A₀.val))
      (hlS : IsLimitDiagram qS)
      {pS : Edge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ qS)) S}
      {rS : Edge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ qS)) A₀.val}
      (hpS : SSet.yonedaEquiv.symm pS.edge = (simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qS)
      (hrS : SSet.yonedaEquiv.symm rS.edge = (simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qS)
      (B : (truncatedObjects 0 (sliceAt X S) : SSet.{u + 1}) _⦋0⦌)
      (hB : B.val = overcategoryVertex pS),
    letI : GrpObj (HomotopyCategory.mk B.val) := hB.symm ▸ constantSliceGrpObj hqS hlS hpS hrS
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
            ((D.markingOfBanding hq hl hp hr bnd).hom ≫ eqToHom (congrArg HomotopyCategory.mk hB)) ≫
            sliceCoefficientProjection pS rS := by
  intro D S c η qS hqS hlS pS rS hpS hrS B hB q hq hl p r hp hr bnd
  obtain ⟨final⟩ := ((isTruncatedObject_neg_two_iff_isHFinal _).1
    ((isTruncatedObject_neg_two_iff_isFinal _).2 ht)).isTerminal_homotopyCategory
  obtain ⟨bang, -⟩ := exists_edge_of_homotopyCategory_hom (final.from (HomotopyCategory.mk S))
  obtain ⟨P⟩ := nonempty_slicePullback hX.connectivityAmbient.isCartesianFibration bang
  obtain ⟨qt, hqt, hlt⟩ := hX.connectivityAmbient.exists_isLimitDiagram (twoPoints : SSet.{u + 1})
    (coprod.desc (SSet.const t) (SSet.const A₀.val))
  obtain ⟨pt, hpt⟩ := exists_cone_edge_leg qt hqt coprod.inl (coprod.inl_desc _ _)
  obtain ⟨rt, hrt⟩ := exists_cone_edge_leg qt hqt coprod.inr (coprod.inr_desc _ _)
  have hTr : IsTruncatedObject 0 (overcategoryVertex pS) :=
    hB ▸ (mem_fullSubcategory_obj_zero _ _).1 B.property
  exact exists_canonicalFixedMark_of_suppliedCoefficient hX ht A A₀ i₀ m f bang P
    hqS hlS hpS hrS hqt hlt hpt hrt hTr B hB hq hl hp hr bnd

end

end HigherToposTheory.RelativeBandFunctor
