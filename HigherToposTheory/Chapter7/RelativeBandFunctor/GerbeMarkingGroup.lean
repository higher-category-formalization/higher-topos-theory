module

import all HigherToposTheory.Chapter7.RelativeBandFunctor.BandingOfMarking
import all HigherToposTheory.Chapter7.BandedGerbeEMAdapter
import all HigherToposTheory.Chapter7.RelativeBandFunctor.GerbeBandingProducts

/-! # Group preservation for descended gerbe markings -/

open CategoryTheory Limits Opposite SSet
open HigherToposTheory.BandedGerbeCompatibility HigherToposTheory.BandedGerbeEMAdapter
open HigherToposTheory.GerbeCohomologyClassification
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory.RelativeBandFunctor

@[instance_reducible]
private def transportSliceGrp {C : Type*} [Category C]
    {a b : CartesianMonoidalCategory C} (h : a = b) {v : C}
    (G : @GrpObj _ _ a v) : @GrpObj _ _ b v := by
  subst b
  exact G

set_option maxHeartbeats 650000 in
set_option backward.isDefEq.respectTransparency false in
private theorem isMonHom_sphereGroupPresentationIso_of_cartSlice_eq
    {C : SSet.{u + 1}} [C.Quasicategory]
    {hC : IsInfinityTopos.{u, u + 1} C} {m : ℕ} {y : C _⦋0⦌}
    (a b : SphereHomotopyGroupData hC m y) (hCart : b.cartSlice = a.cartSlice) :
    letI := a.cartSlice
    letI := a.grpObj
    letI : GrpObj (HomotopyCategory.mk b.t) := transportSliceGrp hCart b.grpObj
    IsMonHom (sphereGroupPresentationIso a b).hom := by
  cases b with
  | mk q hq hlim t τ hτ cart grp hGrp =>
    change cart = a.cartSlice at hCart
    subst cart
    let := a.cartSlice
    let := a.grpObj
    let := grp
    exact isMonHom_truncationComparisonIso hC a.hq a.hlim hq hlim
      a.τ τ a.hτ hτ a.isMonHom_τ hGrp

section

variable {X : SSet.{u + 1}} [X.Quasicategory]
  {hX : IsInfinityTopos.{u, u + 1} X} {m : ℕ}
  {f : (unbandedGerbes X (m + 2) : SSet.{u + 1}) _⦋0⦌}
  (D : GerbeBandDescentData hX m f)

variable [((sliceAt X D.band.base)).Quasicategory]
  {A : (truncatedObjects 0 (sliceAt X D.band.base) : SSet.{u + 1}) _⦋0⦌}
  {q : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ sliceAt X D.band.base}
  (hq : simplicialJoinInr _ _ ≫ q = coprod.desc (SSet.const (unbandedGerbeSliceVertex f)) (SSet.const A.val))
  (hl : IsLimitDiagram q)
  {p₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ q)) (unbandedGerbeSliceVertex f)}
  {p₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ q)) A.val}
  (h₁ : SSet.yonedaEquiv.symm p₁.edge = (simplicialJoinStdIso 0 0).inv ≫
    simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ q)
  (h₂ : SSet.yonedaEquiv.symm p₂.edge = (simplicialJoinStdIso 0 0).inv ≫
    simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ q)

set_option maxHeartbeats 900000 in
set_option backward.isDefEq.respectTransparency false in
private theorem GerbeBandDescentData.isMonHom_markingOfBanding_of_cartSlice_eq
    (G : letI := sliceHomotopyCart hX D.band.base; GrpObj (HomotopyCategory.mk A.val))
    (bnd :
      letI := sliceHomotopyCart hX D.band.base
      letI := G
      GerbeBanding (isInfinityTopos_simplicialOvercategory hX D.band.base) (m + 1)
        (unbandedGerbeSliceVertex f) A hq hl h₁ h₂)
    (hCart :
      letI := sliceHomotopyCart hX D.band.base
      letI := G
      bnd.piData.cartSlice = D.piData.cartSlice) :
    letI := sliceHomotopyCart hX D.band.base
    letI := G
    @IsMonHom _ _ _ _ _ D.band.sliceGrpObj.toMonObj G.toMonObj (D.markingOfBanding hq hl h₁ h₂ bnd).hom := by
  let := sliceHomotopyCart hX D.band.base
  let := G
  let := D.piData.cartSlice
  let R := SSet.mapHomotopyCategory D.r
  let : PreservesLimits R := D.adj.rightAdjoint_preservesLimits
  let : R.Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
  let coeff := sliceRightAdjointConstantIso hq hl h₁ h₂ D.adj
  let compare := sphereGroupPresentationIso D.piData bnd.piData
  let m₀ := D.grpObj.toMonObj
  let m₁ := (transportSliceGrp hCart bnd.piData.grpObj).toMonObj
  let m₂ := (constantSliceGrpObj hq hl h₁ h₂).toMonObj
  let m₃ := R.monObjObj (X := HomotopyCategory.mk A.val)
  have hc : @IsMonHom _ _ _ _ _ m₀ m₁ compare.hom :=
    isMonHom_sphereGroupPresentationIso_of_cartSlice_eq D.piData bnd.piData hCart
  have hb : @IsMonHom _ _ _ _ _ m₁ m₂ bnd.iso.hom := by
    dsimp only [m₁, m₂]
    cases bnd with
    | mk data iso hIso =>
      cases data
      dsimp only at hCart hIso ⊢
      subst hCart
      exact hIso
  have hCoeff : @IsMonHom _ _ _ _ _ m₃ m₂ coeff.hom :=
    isMonHom_sliceRightAdjointConstantIso hq hl h₁ h₂ D.adj
  have hInv : @IsMonHom _ _ _ _ _ m₂ m₃ coeff.inv :=
    @isMonHom_inv_of_iso _ _ _ _ _ m₃ m₂ coeff hCoeff
  exact D.isMonHom_descendMarking ((mem_fullSubcategory_obj_zero _ _).1 A.property)
    G.toMonObj (compare ≪≫ bnd.iso ≪≫ coeff.symm)
    (@isMonHom_comp' _ _ _ _ _ _ m₀ m₁ m₃ _ _ hc
      (@isMonHom_comp' _ _ _ _ _ _ m₁ m₂ m₃ _ _ hb hInv))

set_option maxHeartbeats 900000 in
set_option backward.isDefEq.respectTransparency false in
private theorem GerbeBandDescentData.isMonHom_markingOfBanding
    (G : letI := sliceHomotopyCart hX D.band.base; GrpObj (HomotopyCategory.mk A.val))
    (bnd :
      letI := sliceHomotopyCart hX D.band.base
      letI := G
      GerbeBanding (isInfinityTopos_simplicialOvercategory hX D.band.base) (m + 1)
        (unbandedGerbeSliceVertex f) A hq hl h₁ h₂) :
    letI := sliceHomotopyCart hX D.band.base
    letI := G
    @IsMonHom _ _ _ _ _ D.band.sliceGrpObj.toMonObj G.toMonObj (D.markingOfBanding hq hl h₁ h₂ bnd).hom := by
  let := sliceHomotopyCart hX D.band.base
  let := G
  let bnd' := GerbeBanding.withProducts bnd D.piData.cartSlice
  have h : D.markingOfBanding hq hl h₁ h₂ bnd' = D.markingOfBanding hq hl h₁ h₂ bnd := rfl
  rw [← h]
  exact D.isMonHom_markingOfBanding_of_cartSlice_eq hq hl h₁ h₂ G bnd' rfl

end

end HigherToposTheory.RelativeBandFunctor
