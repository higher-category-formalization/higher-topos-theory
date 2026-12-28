module

import all HigherToposTheory.Chapter7.RelativeBandFunctor.SphereGroupProducts
import all HigherToposTheory.Chapter7.RelativeBandFunctor.ConstantGroupProducts
import all HigherToposTheory.Chapter7.RelativeBandFunctor

/-! # A change of chosen products preserves the underlying gerbe banding -/

open CategoryTheory Limits Opposite SSet
open HigherToposTheory.BandedGerbeCompatibility
open LeanFormalizations.Quasicategories (boundaryLastVertex)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory.RelativeBandFunctor

noncomputable section

variable {C : SSet.{u + 1}} [C.Quasicategory] {hC : IsInfinityTopos.{u, u + 1} C} {y : C _⦋0⦌}
  {m : ℕ}

private def SphereHomotopyGroupData.withProducts (p : SphereHomotopyGroupData hC m y)
    (b : CartesianMonoidalCategory (sliceAt C y).HomotopyCategory) : SphereHomotopyGroupData hC m y :=
  { p with
    cartSlice := b
    grpObj := grpObjChangeProducts p.cartSlice b p.grpObj
    isMonHom_τ := by
      let a := p.cartSlice
      let a₀ := @sphereEvaluationGrpObj _ _ _ _ _ a p.hq p.hlim
      let a₁ := @sphereEvaluationGrpObj _ _ _ _ _ b p.hq p.hlim
      let b₀ := grpObjChangeProducts a b a₀
      let b₁ := grpObjChangeProducts a b p.grpObj
      let := b
      have h₀ : @IsMonHom _ _ _ _ _ a₁.toMonObj b₀.toMonObj (𝟙 _) :=
        isMonHom_sphereEvaluation_changeProducts p.hq p.hlim a b
      have h₁ : @IsMonHom _ _ _ _ _ b₀.toMonObj b₁.toMonObj (homMk p.τ) :=
        isMonHom_changeProducts a b a₀ p.grpObj (homMk p.τ) p.isMonHom_τ
      simpa only [Category.id_comp] using
        (@isMonHom_comp' _ _ _ _ _ _ a₁.toMonObj b₀.toMonObj b₁.toMonObj _ _ h₀ h₁) }

variable [CartesianMonoidalCategory C.HomotopyCategory]
  {A : (truncatedObjects 0 C : SSet.{u + 1}) _⦋0⦌} [GrpObj (HomotopyCategory.mk A.val)]
  {q : simplicialJoin (Δ[0] : SSet.{u + 1}) twoPoints ⟶ C}
  {hq : simplicialJoinInr _ _ ≫ q = coprod.desc (SSet.const y) (SSet.const A.val)} {hl : IsLimitDiagram q}
  {p₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ q)) y}
  {p₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ q)) A.val}
  {h₁ : SSet.yonedaEquiv.symm p₁.edge = (simplicialJoinStdIso 0 0).inv ≫
    simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ q}
  {h₂ : SSet.yonedaEquiv.symm p₂.edge = (simplicialJoinStdIso 0 0).inv ≫
    simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ q}

private def GerbeBanding.withProducts (p : GerbeBanding hC m y A hq hl h₁ h₂)
    (b : CartesianMonoidalCategory (sliceAt C y).HomotopyCategory) : GerbeBanding hC m y A hq hl h₁ h₂ :=
  { piData := SphereHomotopyGroupData.withProducts p.piData b
    iso := p.iso
    isMonHom := by
      let a := p.piData.cartSlice
      let a₀ := @constantSliceGrpObj C _ _ y A.val a _ q hq hl p₁ p₂ h₁ h₂
      let a₁ := @constantSliceGrpObj C _ _ y A.val b _ q hq hl p₁ p₂ h₁ h₂
      let b₀ := grpObjChangeProducts a b p.piData.grpObj
      let b₁ := grpObjChangeProducts a b a₀
      let := b
      have h₀ : @IsMonHom _ _ _ _ _ b₀.toMonObj b₁.toMonObj p.iso.hom :=
        isMonHom_changeProducts a b p.piData.grpObj a₀ p.iso.hom p.isMonHom
      have h₁' : @IsMonHom _ _ _ _ _ b₁.toMonObj a₁.toMonObj (𝟙 _) :=
        isMonHom_constantSlice_changeProducts hq hl h₁ h₂ a b
      change @IsMonHom _ _ _ _ _ b₀.toMonObj a₁.toMonObj p.iso.hom
      simpa only [Category.comp_id] using
        (@isMonHom_comp' _ _ _ _ _ _ b₀.toMonObj b₁.toMonObj a₁.toMonObj _ _ h₀ h₁') }

end

end HigherToposTheory.RelativeBandFunctor
