module

import all HigherToposTheory.Chapter7.BandedGerbeCompatibility
import all HigherToposTheory.Chapter7.RelativeBandFunctor.ApexCoefficientMap
import all HigherToposTheory.Chapter7.RelativeBandFunctor.Descent
import all HigherToposTheory.Chapter7.RelativeBandFunctor.GerbeMarkings
import all HigherToposTheory.Chapter7.RelativeBandFunctor.CotensorCoherence

/-! # The descended gerbe marking as a sphere-apex coefficient map -/

open CategoryTheory Limits Opposite SSet
open HigherToposTheory.BandedGerbeCompatibility HigherToposTheory.GerbeCohomologyClassification
open LeanFormalizations.Quasicategories (boundaryLastVertex)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory.RelativeBandFunctor

section

variable {X : SSet.{u + 1}} [X.Quasicategory]
  {hX : IsInfinityTopos.{u, u + 1} X} {m : ℕ}
  {f : (unbandedGerbes X (m + 2) : SSet.{u + 1}) _⦋0⦌}
  (D : GerbeBandDescentData hX m f)

variable [((sliceAt X D.band.base)).Quasicategory] [CartesianMonoidalCategory ((sliceAt X D.band.base)).HomotopyCategory]
  {A : (truncatedObjects 0 (sliceAt X D.band.base) : SSet.{u + 1}) _⦋0⦌} [GrpObj (HomotopyCategory.mk A.val)]
  {q : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ (sliceAt X D.band.base)}
  (hq : simplicialJoinInr _ _ ≫ q = coprod.desc (SSet.const (unbandedGerbeSliceVertex f)) (SSet.const A.val))
  (hl : IsLimitDiagram q)
  {p₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ q)) (unbandedGerbeSliceVertex f)}
  {p₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ q)) A.val}
  (h₁ : SSet.yonedaEquiv.symm p₁.edge = (simplicialJoinStdIso 0 0).inv ≫
    simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ q)
  (h₂ : SSet.yonedaEquiv.symm p₂.edge = (simplicialJoinStdIso 0 0).inv ≫
    simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ q)
  (bnd : GerbeBanding (isInfinityTopos_simplicialOvercategory hX D.band.base) (m + 1) (unbandedGerbeSliceVertex f) A hq hl h₁ h₂)



set_option maxHeartbeats 750000 in
set_option backward.isDefEq.respectTransparency false in
private theorem GerbeBandDescentData.markingOfBanding_eq_apexCoefficientMap :
    let J := SSet.mapHomotopyCategory (simplicialOvercategoryProjection
      (SSet.const (unbandedGerbeSliceVertex f) : (Δ[0] : SSet.{u + 1}) ⟶ sliceAt X D.band.base))
    let β := J.map bnd.iso.hom ≫ eqToHom (congrArg HomotopyCategory.mk
      (simplicialOvercategoryProjection_overcategoryVertex p₁)) ≫ homMk p₂
    let hApex := projection_cotensorEvaluation_eq_limitConeApex D.q D.hq (boundaryLastVertex (m + 2))
    homMk D.totalTruncationEdge ≫ (D.markingOfBanding hq hl h₁ h₂ bnd).hom =
      eqToHom (congrArg HomotopyCategory.mk hApex) ≫
        apexCoefficientMap bnd.piData β D.hq D.hlim := by
  intro J β hApex
  have hA := apexCoefficientMap_eq_projectedTruncation bnd.piData β D.hq D.hlim
  change eqToHom (congrArg HomotopyCategory.mk hApex) ≫
    apexCoefficientMap bnd.piData β D.hq D.hlim =
    J.map (homMk (bnd.piData.transportedTruncation D.hq D.hlim)) ≫ β at hA
  refine (D.markingOfBanding_totalTruncation hq hl h₁ h₂ bnd).trans ?_
  change J.map (homMk (bnd.piData.transportedTruncation D.hq D.hlim) ≫ bnd.iso.hom) ≫
        eqToHom (congrArg HomotopyCategory.mk (simplicialOvercategoryProjection_overcategoryVertex p₁)) ≫
        homMk p₂ = _
  rw [J.map_comp, Category.assoc]
  exact hA.symm

end

end HigherToposTheory.RelativeBandFunctor
