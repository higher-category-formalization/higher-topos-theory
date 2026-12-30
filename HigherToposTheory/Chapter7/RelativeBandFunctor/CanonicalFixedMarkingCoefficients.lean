module

import all HigherToposTheory.Chapter7.RelativeBandFunctor.CanonicalFixedMarking
import all HigherToposTheory.Chapter7.RelativeBandFunctor.FinalConstantProjection
import all HigherToposTheory.Chapter7.RelativeBandFunctor.FinalBandCoefficientGroup
import all HigherToposTheory.Chapter7.RelativeBandFunctor.FinalSliceConstantIso
import all HigherToposTheory.Chapter7.RelativeBandFunctor.GerbeMarkingGroup
import all HigherToposTheory.Chapter7.BandedGerbeBaseChange
import HigherToposTheory.Chapter7.BandedGerbeLemma

/-! # The canonical fixed marking on a prescribed coefficient presentation -/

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
private theorem exists_canonicalFixedMark_of_suppliedCoefficient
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
      (_hTr : IsTruncatedObject 0 (overcategoryVertex pS))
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
  intro D S c η bang P qS qt hqS hlS pS rS hpS hrS hqt hlt pt rt hpt hrt hTr B hB
  let B₀ : (truncatedObjects 0 (sliceAt X S) : SSet.{u + 1}) _⦋0⦌ :=
    ⟨overcategoryVertex pS, (mem_fullSubcategory_obj_zero _ _).2 hTr⟩
  have hEq : B = B₀ := Subtype.ext hB
  subst B
  intro q hq hl p r hp hr bnd
  have h := exists_canonicalFixedMark hX ht A A₀ i₀ m f bang P hqS hlS hpS hrS
    hqt hlt hpt hrt hTr hq hl hp hr bnd
  have hId : eqToHom (congrArg HomotopyCategory.mk hB) = 𝟙 (HomotopyCategory.mk (overcategoryVertex pS)) :=
    eqToHom_refl _ _
  rw [hId, Category.comp_id]
  exact h

end

end HigherToposTheory.RelativeBandFunctor
