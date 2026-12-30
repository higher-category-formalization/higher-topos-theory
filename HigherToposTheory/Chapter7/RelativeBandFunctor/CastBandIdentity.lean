module

import all HigherToposTheory.Chapter7.BandedGerbeCompatibility

/-! # The identity-band test under equality of source gerbe vertices -/

open CategoryTheory Limits SSet
open HigherToposTheory.BandedGerbeCompatibility
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory.RelativeBandFunctor

private theorem inducedSliceEndOfBanding_castSource_iff
    {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X)
    [CartesianMonoidalCategory X.HomotopyCategory]
    {m : ℕ} {y y' z : X _⦋0⦌} (hy : y = y')
    (A : (truncatedObjects 0 X : SSet.{u + 1}) _⦋0⦌) [GrpObj (HomotopyCategory.mk A.val)]
    {qy qz : simplicialJoin (Δ[0] : SSet.{u + 1}) twoPoints ⟶ X}
    (hqy : simplicialJoinInr _ _ ≫ qy = coprod.desc (SSet.const y) (SSet.const A.val))
    (hqy' : simplicialJoinInr _ _ ≫ qy = coprod.desc (SSet.const y') (SSet.const A.val))
    (hly : IsLimitDiagram qy)
    {py₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ qy)) y}
    {py₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ qy)) A.val}
    (hy₁ : SSet.yonedaEquiv.symm py₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qy)
    (hy₂ : SSet.yonedaEquiv.symm py₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qy)
    (hqz : simplicialJoinInr _ _ ≫ qz = coprod.desc (SSet.const z) (SSet.const A.val))
    (hlz : IsLimitDiagram qz)
    {pz₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ qz)) z}
    {pz₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ qz)) A.val}
    (hz₁ : SSet.yonedaEquiv.symm pz₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qz)
    (hz₂ : SSet.yonedaEquiv.symm pz₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qz)
    (by₀ : GerbeBanding hX m y A hqy hly hy₁ hy₂)
    (bz : GerbeBanding hX m z A hqz hlz hz₁ hz₂)
    (k : HomotopyCategory.mk y ⟶ HomotopyCategory.mk z) :
    inducedSliceEndOfBanding hX A hqy' hly (πK₁ := py₁.ofEq rfl hy) (by exact hy₁) hy₂
        hqz hlz hz₁ hz₂ (by₀.castBase hy hqy') bz (eqToHom (congrArg HomotopyCategory.mk hy.symm) ≫ k) = 𝟙 _ ↔
      inducedSliceEndOfBanding hX A hqy hly hy₁ hy₂ hqz hlz hz₁ hz₂ by₀ bz k = 𝟙 _ := by
  subst y'
  simp only [eqToHom_refl, Category.id_comp, GerbeBanding.castBase]
  rfl

end HigherToposTheory.RelativeBandFunctor
