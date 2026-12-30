module

import all HigherToposTheory.Chapter7.RelativeBandFunctor.SliceComparisonSupport
import all HigherToposTheory.Chapter7.RelativeBandFunctor.CotensorCoherence

/-! # Matching the apex comparisons along common slice faces -/

open CategoryTheory Opposite SSet
open HigherToposTheory.BandedGerbeCompatibility
open LeanFormalizations.Quasicategories (arrowEndpoint)
open scoped Simplicial

universe u

namespace HigherToposTheory.RelativeBandFunctor

set_option maxHeartbeats 650000 in
set_option backward.isDefEq.respectTransparency false in
private theorem rightConeComparisonFromSlice_match
    {X : SSet.{u + 1}} [X.Quasicategory] {m : ℕ} {Z : X _⦋0⦌}
    {v : (sliceAt X Z) _⦋0⦌}
    {q : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[m + 1 + 1 + 1] : SSet.{u + 1}) ⟶ sliceAt X Z}
    (hq : simplicialJoinInr _ _ ≫ q = SSet.const v) (hl : IsLimitDiagram q)
    {d₀ d₁ : sphereRightCone.{u} m ⟶ X}
    (hd₀ : d₀.app (op ⦋0⦌) (sphereRightConeVertex m) = Z)
    (hd₁ : d₁.app (op ⦋0⦌) (sphereRightConeVertex m) = Z)
    (he₀ : d₀ = overcategoryJoinDiagram (SSet.const Z) (SSet.const v))
    (he₁ : d₁ = overcategoryJoinDiagram (SSet.const Z) (SSet.const v))
    {r₀ r₁ : simplicialJoin (Δ[0] : SSet.{u + 1}) (sphereRightCone m) ⟶ X}
    (hr₀ : simplicialJoinInr _ _ ≫ r₀ = d₀) (hl₀ : IsLimitDiagram r₀)
    (hr₁ : simplicialJoinInr _ _ ≫ r₁ = d₁) (hl₁ : IsLimitDiagram r₁)
    (hr : r₀ = r₁) {a : (sliceAt X Z) _⦋0⦌} (ha : limitConeApex q = a) :
    let i₀ := rightConeComparisonFromSlice hq hl hd₀ he₀ hr₀ hl₀ ha
    let i₁ := rightConeComparisonFromSlice hq hl hd₁ he₁ hr₁ hl₁ ha
    let e := eqToHom (congrArg HomotopyCategory.mk
      (rightConeSliceVertex_eq (he₀.trans he₁.symm) hd₀ hd₁ hr₀ hr₁ hr))
    i₀.hom ≫ e = i₁.hom ∧ i₀.inv ≫ i₁.hom = e ∧
      eqToHom (congrArg HomotopyCategory.mk
        (rightConeSliceVertex_eq (he₀.trans he₁.symm) hd₀ hd₁ hr₀ hr₁ hr).symm) ≫ i₀.inv = i₁.inv := by
  subst d₀ d₁ r₁
  intro i₀ i₁ H
  have h : i₀ = i₁ := rfl
  change i₀.hom ≫ 𝟙 _ = i₁.hom ∧ i₀.inv ≫ i₁.hom = 𝟙 _ ∧ 𝟙 _ ≫ i₀.inv = i₁.inv
  rw [← h]
  exact ⟨Category.comp_id _, i₀.inv_hom_id, Category.id_comp _⟩

set_option maxHeartbeats 650000 in
set_option backward.isDefEq.respectTransparency false in
private theorem limitConeApexIso_comp_rightConeComparisonFromSlice
    {X : SSet.{u + 1}} [X.Quasicategory] {m : ℕ} {Z : X _⦋0⦌}
    {v : (sliceAt X Z) _⦋0⦌}
    {q₁ q₂ : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[m + 1 + 1 + 1] : SSet.{u + 1}) ⟶ sliceAt X Z}
    (hq₁ : simplicialJoinInr _ _ ≫ q₁ = SSet.const v) (hl₁ : IsLimitDiagram q₁)
    (hq₂ : simplicialJoinInr _ _ ≫ q₂ = SSet.const v) (hl₂ : IsLimitDiagram q₂)
    {d : sphereRightCone.{u} m ⟶ X} (hd : d.app (op ⦋0⦌) (sphereRightConeVertex m) = Z)
    (he : d = overcategoryJoinDiagram (SSet.const Z) (SSet.const v))
    {r : simplicialJoin (Δ[0] : SSet.{u + 1}) (sphereRightCone m) ⟶ X}
    (hr : simplicialJoinInr _ _ ≫ r = d) (hlr : IsLimitDiagram r)
    {a : (sliceAt X Z) _⦋0⦌} (ha : limitConeApex q₁ = a)
    {b : (sliceAt X Z) _⦋0⦌} (hb : limitConeApex q₂ = b) :
    eqToHom (congrArg HomotopyCategory.mk ha.symm) ≫
      (limitConeApexIso hq₁ hl₁ hq₂ hl₂).hom ≫
        eqToHom (congrArg HomotopyCategory.mk hb) ≫
          (rightConeComparisonFromSlice hq₂ hl₂ hd he hr hlr hb).hom =
      (rightConeComparisonFromSlice hq₁ hl₁ hd he hr hlr ha).hom := by
  let r₁ := overcategoryAmbientCone (SSet.const Z) q₁
  let r₂ := overcategoryAmbientCone (SSet.const Z) q₂
  have hr₁ : simplicialJoinInr _ _ ≫ r₁ = d := by
    dsimp only [r₁]
    rw [he, simplicialJoinInr_overcategoryAmbientCone, hq₁]
  have hr₂ : simplicialJoinInr _ _ ≫ r₂ = d := by
    dsimp only [r₂]
    rw [he, simplicialJoinInr_overcategoryAmbientCone, hq₂]
  have hv₁ : rightConeSliceVertex hd hr₁ = limitConeApex q₁ :=
    (rightConeSliceVertex_eq he hd _ hr₁ _ rfl).trans (rightConeSliceVertex_overcategoryAmbientCone q₁ hq₁)
  have hv₂ : rightConeSliceVertex hd hr₂ = limitConeApex q₂ :=
    (rightConeSliceVertex_eq he hd _ hr₂ _ rfl).trans (rightConeSliceVertex_overcategoryAmbientCone q₂ hq₂)
  rw [limitConeApexIso_eq_rightConeSliceIso hq₁ hl₁ hq₂ hl₂ hd he hr₁ hr₂ hv₁ hv₂]
  dsimp only [rightConeComparisonFromSlice, Iso.trans_hom, eqToIso.hom]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  erw [rightConeSliceIso_trans]

end HigherToposTheory.RelativeBandFunctor
