module

import all HigherToposTheory.Chapter6.HomotopyGroupMapLaws
import all HigherToposTheory.Chapter6.SphereEvaluationFunctors
import all HigherToposTheory.Chapter7.BandedGerbeCompatibility
import all HigherToposTheory.Chapter7.BandedGerbeEMAdapter

/-! # Transport of sphere cone comparisons under base change -/

open CategoryTheory Limits Opposite SSet
open HigherToposTheory.BandedGerbeCompatibility
open scoped Simplicial

universe u

namespace HigherToposTheory.RelativeBandFunctor

/-- If the image cones are limits, the comparison of their apices is the image
of the original comparison, with endpoints transported along the cone maps. -/
private theorem limitConeApexIso_hom_map {C D K : SSet.{u + 1}} [C.Quasicategory]
    [D.Quasicategory] (F : C ⟶ D) {x : C _⦋0⦌}
    {q₀ q₁ : simplicialJoin (Δ[0] : SSet.{u + 1}) K ⟶ C}
    (hq₀ : simplicialJoinInr _ _ ≫ q₀ = SSet.const x)
    (hq₁ : simplicialJoinInr _ _ ≫ q₁ = SSet.const x)
    (h₀ : IsLimitDiagram q₀) (h₁ : IsLimitDiagram q₁)
    (h₀' : IsLimitDiagram (q₀ ≫ F)) (h₁' : IsLimitDiagram (q₁ ≫ F)) :
    let x' := F.app (op ⦋0⦌) x
    have hbase (q : simplicialJoin (Δ[0] : SSet.{u + 1}) K ⟶ C)
        (hq : simplicialJoinInr _ _ ≫ q = SSet.const x) :
        simplicialJoinInr _ _ ≫ (q ≫ F) = SSet.const x' := by
      rw [← Category.assoc, hq, SSet.const_comp]
    have hapex (q : simplicialJoin (Δ[0] : SSet.{u + 1}) K ⟶ C) :
        F.app (op ⦋0⦌) (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ q)) =
          SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ (q ≫ F)) :=
      (SSet.yonedaEquiv_comp _ F).symm.trans
        (congrArg SSet.yonedaEquiv (Category.assoc _ _ _))
    homotopyCategoryMap F (limitConeApexIso hq₀ h₀ hq₁ h₁).hom ≫
        eqToHom (congrArg HomotopyCategory.mk (hapex q₁)) =
      eqToHom (congrArg HomotopyCategory.mk (hapex q₀)) ≫
        (limitConeApexIso (hbase q₀ hq₀) h₀' (hbase q₁ hq₁) h₁').hom := by
  intro x' hbase hapex
  let p : K ⟶ C := SSet.const x
  let p' : K ⟶ D := SSet.const x'
  let : (simplicialOvercategory p).Quasicategory := quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory p').Quasicategory := quasicategory_simplicialOvercategory _
  let Φ := constSliceMap F K x
  let J := simplicialOvercategoryProjection p
  let J' := simplicialOvercategoryProjection p'
  let v₀ := coneSliceVertex q₀ hq₀
  let v₁ := coneSliceVertex q₁ hq₁
  let u := (limitConeIso hq₀ h₀ hq₁ h₁).hom
  let u' := (limitConeIso (hbase q₀ hq₀) h₀' (hbase q₁ hq₁) h₁').hom
  let hv₀ := constSliceMap_coneSliceVertex F hq₀ (hbase q₀ hq₀)
  let hv₁ := constSliceMap_coneSliceVertex F hq₁ (hbase q₁ hq₁)
  have hΦ : Φ ≫ J' = J ≫ F := simplicialOvercategoryChange_projection _ _ _ _
  let κ (v : (simplicialOvercategory p) _⦋0⦌) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hΦ (op ⦋0⦌)) v
  have hU :
      eqToHom (congrArg HomotopyCategory.mk hv₀.symm) ≫
        homotopyCategoryMap Φ u ≫ eqToHom (congrArg HomotopyCategory.mk hv₁) = u' := by
    apply ((isTruncatedObject_neg_two_iff_isHFinal _).1
      ((isTruncatedObject_neg_two_iff_isFinal _).2
        (isFinal_coneSliceVertex h₁' (hbase q₁ hq₁)))).isTerminal_homotopyCategory.some.hom_ext
  have hJ := congrArg (homotopyCategoryMap J') hU
  simp only [homotopyCategoryMap_comp] at hJ
  rw [BandedGerbeEMAdapter.homotopyCategoryMap_eqToHom J' hv₀.symm,
    BandedGerbeEMAdapter.homotopyCategoryMap_eqToHom J' hv₁] at hJ
  have hN := homotopyCategoryMap_comp_eq_law hΦ u
  change eqToHom (congrArg HomotopyCategory.mk (κ v₀).symm) ≫
    homotopyCategoryMap J' (homotopyCategoryMap Φ u) ≫ eqToHom (congrArg HomotopyCategory.mk (κ v₁)) =
    homotopyCategoryMap (J ≫ F) u at hN
  rw [← homotopyCategoryMap_comp_law J F] at hN
  let a₀ := simplicialOvercategoryProjection_coneSliceVertex q₀ hq₀
  let a₁ := simplicialOvercategoryProjection_coneSliceVertex q₁ hq₁
  let a₀' := simplicialOvercategoryProjection_coneSliceVertex (q₀ ≫ F) (hbase q₀ hq₀)
  let a₁' := simplicialOvercategoryProjection_coneSliceVertex (q₁ ≫ F) (hbase q₁ hq₁)
  let l := congrArg HomotopyCategory.mk
    ((hapex q₀).trans a₀'.symm |>.trans (congrArg (fun z ↦ J'.app (op ⦋0⦌) z) hv₀.symm))
  let r := congrArg HomotopyCategory.mk
    ((congrArg (fun z ↦ J'.app (op ⦋0⦌) z) hv₁).trans a₁')
  have hLeft := congrArg (fun m ↦ eqToHom (l.trans (congrArg HomotopyCategory.mk (κ v₀))) ≫ m ≫
    eqToHom ((congrArg HomotopyCategory.mk (κ v₁).symm).trans r)) hN
  have hRight := congrArg (fun m ↦
    eqToHom (congrArg HomotopyCategory.mk ((hapex q₀).trans a₀'.symm)) ≫ m ≫
    eqToHom (congrArg HomotopyCategory.mk a₁')) hJ.symm
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans] at hLeft hRight
  change homotopyCategoryMap F
      (eqToHom (congrArg HomotopyCategory.mk a₀.symm) ≫ homotopyCategoryMap J u ≫
        eqToHom (congrArg HomotopyCategory.mk a₁)) ≫
      eqToHom (congrArg HomotopyCategory.mk (hapex q₁)) =
    eqToHom (congrArg HomotopyCategory.mk (hapex q₀)) ≫
      eqToHom (congrArg HomotopyCategory.mk a₀'.symm) ≫ homotopyCategoryMap J' u' ≫
      eqToHom (congrArg HomotopyCategory.mk a₁')
  rw [homotopyCategoryMap_comp F, homotopyCategoryMap_comp F,
    BandedGerbeEMAdapter.homotopyCategoryMap_eqToHom F a₀.symm,
    BandedGerbeEMAdapter.homotopyCategoryMap_eqToHom F a₁]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
  exact hLeft.symm.trans hRight.symm

end HigherToposTheory.RelativeBandFunctor
