module

import all HigherToposTheory.Chapter7.RelativeBandFunctor.BandSource
import HigherToposTheory.Chapter7.BandedGerbeCompatibility

/-! # The marked equation for a relative band square

The canonical comparison with the constant coefficient identifies the marking
equation in the relative band category with the equality in the pullback slice.
-/

open CategoryTheory Limits Opposite SSet
open HigherToposTheory.BandedGerbeCompatibility
open LeanFormalizations.Quasicategories (IsFinal exists_edge_of_homotopyCategory_hom)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory.RelativeBandFunctor

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
private theorem band_comp_eq_marking_iff_slice {X : SSet.{u + 1}} [X.Quasicategory]
    {hX : IsInfinityTopos.{u, u + 1} X} {a b c : RelativeBand hX} (hc : IsFinal X c.base)
    (f : a ⟶ b) (α : a ⟶ c) (β : b ⟶ c)
    (s : Edge a.arrowVertex b.arrowVertex) (hs : homMk s = f.hom)
    (P : SlicePullback (SSet.const a.base) (SSet.const b.base)
      (SSet.yonedaEquiv.symm ((s.map (discreteArrowCartTarget X)).ofEq
        a.discreteArrowCartTarget_arrowVertex b.discreteArrowCartTarget_arrowVertex).edge))
    {A : X _⦋0⦌} (i : (bandToSource hX).obj c ≅ HomotopyCategory.mk A)
    {q₀ q₁ : simplicialJoin (Δ[0] : SSet.{u + 1}) twoPoints ⟶ X}
    (hq₀ : simplicialJoinInr _ _ ≫ q₀ = coprod.desc (SSet.const a.base) (SSet.const A))
    (hl₀ : IsLimitDiagram q₀)
    {p₀ : Edge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ q₀)) a.base}
    {r₀ : Edge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ q₀)) A}
    (hp₀ : SSet.yonedaEquiv.symm p₀.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ q₀)
    (hr₀ : SSet.yonedaEquiv.symm r₀.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ q₀)
    (p₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ q₁)) b.base)
    (r₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ q₁)) A)
    (μ₀ : HomotopyCategory.mk a.sliceVertex ⟶ HomotopyCategory.mk (overcategoryVertex p₀))
    (μ₁ : HomotopyCategory.mk b.sliceVertex ⟶ HomotopyCategory.mk (overcategoryVertex p₁))
    (hα : eqToHom (bandToSource_obj a).symm ≫ (bandToSource hX).map α ≫ i.hom =
      homotopyCategoryMap (simplicialOvercategoryProjection (SSet.const a.base)) μ₀ ≫
        eqToHom (congrArg HomotopyCategory.mk
          (simplicialOvercategoryProjection_overcategoryVertex p₀)) ≫ homMk r₀)
    (hβ : eqToHom (bandToSource_obj b).symm ≫ (bandToSource hX).map β ≫ i.hom =
      homotopyCategoryMap (simplicialOvercategoryProjection (SSet.const b.base)) μ₁ ≫
        eqToHom (congrArg HomotopyCategory.mk
          (simplicialOvercategoryProjection_overcategoryVertex p₁)) ≫ homMk r₁) :
    f ≫ β = α ↔
      sliceMapOfEdge s P ≫ homotopyCategoryMap P.functor μ₁ ≫
        pullbackConstantSliceMap P p₁ r₁ hq₀ hl₀ hp₀ hr₀ = μ₀ := by
  let J := bandToSource hX
  let J₀ : sliceAt X a.base ⟶ X := simplicialOvercategoryProjection (SSet.const a.base)
  let J₁ : sliceAt X b.base ⟶ X := simplicialOvercategoryProjection (SSet.const b.base)
  let k₀ := eqToHom (congrArg HomotopyCategory.mk
    (simplicialOvercategoryProjection_overcategoryVertex p₀)) ≫ homMk r₀
  let k₁ := eqToHom (congrArg HomotopyCategory.mk
    (simplicialOvercategoryProjection_overcategoryVertex p₁)) ≫ homMk r₁
  let θ := pullbackConstantSliceMap P p₁ r₁ hq₀ hl₀ hp₀ hr₀
  change f ≫ β = α ↔ sliceMapOfEdge s P ≫ homotopyCategoryMap P.functor μ₁ ≫ θ = μ₀
  have hNat : homMk (P.edge b.sliceVertex) ≫ homotopyCategoryMap J₁ μ₁ =
      homotopyCategoryMap J₀ (homotopyCategoryMap P.functor μ₁) ≫
        homMk (P.edge (overcategoryVertex p₁)) := by
    let : (sliceAt X b.base).Quasicategory := quasicategory_simplicialOvercategory _
    obtain ⟨t, rfl⟩ := exists_edge_of_homotopyCategory_hom μ₁
    exact P.homMk_edge_naturality t
  have hCoef : homotopyCategoryMap J₀ θ ≫ k₀ =
      homMk (P.edge (overcategoryVertex p₁)) ≫ k₁ :=
    sliceSourceHom_pullbackConstantSliceMap_comp P p₁ r₁ hq₀ hl₀ hp₀ hr₀
  have hθ : eqToHom (bandToSource_obj a).symm ≫ J.map (f ≫ β) ≫ i.hom =
      homotopyCategoryMap J₀ (sliceMapOfEdge s P ≫ homotopyCategoryMap P.functor μ₁ ≫ θ) ≫ k₀ := by
    calc
      _ = (eqToHom (bandToSource_obj a).symm ≫ J.map f ≫ eqToHom (bandToSource_obj b)) ≫
          (eqToHom (bandToSource_obj b).symm ≫ J.map β ≫ i.hom) := by
        rw [Functor.map_comp]
        simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      _ = (homotopyCategoryMap J₀ (sliceMapOfEdge s P) ≫ homMk (P.edge b.sliceVertex)) ≫
          (homotopyCategoryMap J₁ μ₁ ≫ k₁) := by
        rw [bandToSource_map_eq_sliceMapOfEdge f s hs P, hβ]
      _ = homotopyCategoryMap J₀ (sliceMapOfEdge s P) ≫
          (homMk (P.edge b.sliceVertex) ≫ homotopyCategoryMap J₁ μ₁) ≫ k₁ := by
        simp only [Category.assoc]
      _ = homotopyCategoryMap J₀ (sliceMapOfEdge s P) ≫
          homotopyCategoryMap J₀ (homotopyCategoryMap P.functor μ₁) ≫
          homotopyCategoryMap J₀ θ ≫ k₀ := by
        rw [hNat, Category.assoc, ← hCoef]
      _ = _ := by simp only [homotopyCategoryMap_comp, Category.assoc]
  let E := constantSliceRepresentableEquiv hq₀ hl₀ hp₀ hr₀ (HomotopyCategory.mk a.sliceVertex)
  have hInject : Function.Injective (fun k : a ⟶ c ↦
      eqToHom (bandToSource_obj a).symm ≫ J.map k ≫ i.hom) := fun x y h ↦
    bandToSource_map_injective_of_final hc
      ((cancel_mono i.hom).1 ((cancel_epi (eqToHom (bandToSource_obj a).symm)).1 h))
  constructor
  · intro h
    apply E.injective
    change E (sliceMapOfEdge s P ≫ homotopyCategoryMap P.functor μ₁ ≫ θ) = E μ₀
    simp only [E, constantSliceRepresentableEquiv_apply]
    change homotopyCategoryMap J₀ _ ≫ k₀ = homotopyCategoryMap J₀ μ₀ ≫ k₀
    rw [← hθ, h]
    exact hα
  · intro h
    apply hInject
    change eqToHom (bandToSource_obj a).symm ≫ J.map (f ≫ β) ≫ i.hom =
      eqToHom (bandToSource_obj a).symm ≫ J.map α ≫ i.hom
    rw [hθ, h]
    exact hα.symm

end HigherToposTheory.RelativeBandFunctor
