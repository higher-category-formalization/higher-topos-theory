module

import all HigherToposTheory.Chapter7.RelativeBandFunctor.ChangeGroupProducts
import HigherToposTheory.Chapter7.BandedGerbeCompatibility
import HigherToposTheory.Chapter7.RelativeBandFunctor

/-! # The constant coefficient group and changes of chosen finite products -/

open CategoryTheory Limits Opposite SSet
open HigherToposTheory.BandedGerbeCompatibility
open scoped Simplicial CategoryTheory.Prod CategoryTheory.MonObj

universe u

namespace HigherToposTheory.RelativeBandFunctor

noncomputable section

variable {C : SSet.{u + 1}} [C.Quasicategory] [CartesianMonoidalCategory C.HomotopyCategory]
  {y A : C _⦋0⦌} [GrpObj (HomotopyCategory.mk A)]
  {q : simplicialJoin (Δ[0] : SSet.{u + 1}) twoPoints ⟶ C}
  (hq : simplicialJoinInr _ _ ≫ q = coprod.desc (SSet.const y) (SSet.const A)) (hl : IsLimitDiagram q)
  {p₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ q)) y}
  {p₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ q)) A}
  (h₁ : SSet.yonedaEquiv.symm p₁.edge = (simplicialJoinStdIso 0 0).inv ≫
    simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ q)
  (h₂ : SSet.yonedaEquiv.symm p₂.edge = (simplicialJoinStdIso 0 0).inv ≫
    simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ q)

local notation "H" => HomotopyCategory (sliceAt C y)
local notation "K" => HomotopyCategory.mk (overcategoryVertex p₁)

set_option maxHeartbeats 500000 in
private theorem constantSlice_mul_changeProducts (a b : CartesianMonoidalCategory H)
    {Z : H} (f g : Z ⟶ K) :
    (letI := a; letI : GrpObj K := constantSliceGrpObj hq hl h₁ h₂; f * g) =
      (letI := b; letI : GrpObj K := constantSliceGrpObj hq hl h₁ h₂; f * g) := by
  let e := constantSliceRepresentableEquiv hq hl h₁ h₂ Z
  apply e.injective
  have h (cart : CartesianMonoidalCategory H) :
      e (letI := cart; letI : GrpObj K := constantSliceGrpObj hq hl h₁ h₂; f * g) = e f * e g := by
    simpa only [e, constantSliceRepresentableEquiv_apply] using
      (@constantSliceGrpObj_mul_comp C _ _ y A cart _ q hq hl p₁ p₂ h₁ h₂ Z f g)
  exact (h a).trans (h b).symm

private theorem isMonHom_constantSlice_changeProducts (a b : CartesianMonoidalCategory H) :
    let A₀ := @constantSliceGrpObj C _ _ y A a _ q hq hl p₁ p₂ h₁ h₂
    let B := @constantSliceGrpObj C _ _ y A b _ q hq hl p₁ p₂ h₁ h₂
    @IsMonHom _ _ b.toMonoidalCategory _ _ (grpObjChangeProducts a b A₀).toMonObj B.toMonObj (𝟙 K) := by
  intro A₀ B
  exact @isMonHom_of_comp_mul _ _ b K K (grpObjChangeProducts a b A₀).toMonObj B.toMonObj
    (Iso.refl K) (fun {_} f g ↦ by
      simp only [Iso.refl_hom, Category.comp_id]
      exact (grpObjChangeProducts_mul a b A₀ f g).symm.trans
        (constantSlice_mul_changeProducts hq hl h₁ h₂ a b f g))

end

end HigherToposTheory.RelativeBandFunctor
