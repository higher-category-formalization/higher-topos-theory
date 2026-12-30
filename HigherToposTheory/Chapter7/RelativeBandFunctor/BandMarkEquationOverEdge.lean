module

import all HigherToposTheory.Chapter7.RelativeBandFunctor.ConstantBandEquation
import all HigherToposTheory.Chapter7.RelativeBandFunctor.BandSource
import HigherToposTheory.Chapter7.BandedGerbeCompatibility

/-! # The marking equation over a prescribed base edge -/

open CategoryTheory Limits Opposite SSet
open HigherToposTheory.BandedGerbeCompatibility
open LeanFormalizations.Quasicategories (IsFinal exists_edge_of_homotopyCategory_hom)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory.RelativeBandFunctor

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
private theorem band_comp_eq_marking_iff_reindexedSlice {X : SSet.{u + 1}} [X.Quasicategory]
    {hX : IsInfinityTopos.{u, u + 1} X} {a b c : RelativeBand hX} (hc : IsFinal X c.base)
    (f : a ⟶ b) (α : a ⟶ c) (β : b ⟶ c)
    (s : Edge a.arrowVertex b.arrowVertex) (hs : homMk s = f.hom)
    (e : Edge a.base b.base)
    (he : ((s.map (discreteArrowCartTarget X)).ofEq
        a.discreteArrowCartTarget_arrowVertex b.discreteArrowCartTarget_arrowVertex) = e)
    (P : SlicePullback (SSet.const a.base) (SSet.const b.base) (SSet.yonedaEquiv.symm e.edge))
    (ψ : HomotopyCategory.mk a.sliceVertex ⟶
      HomotopyCategory.mk (P.functor.app (op ⦋0⦌) b.sliceVertex))
    (hψ : HEq (sliceMapOfEdge s (he.symm ▸ P)) ψ)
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
      ψ ≫ homotopyCategoryMap P.functor μ₁ ≫ pullbackConstantSliceMap P p₁ r₁ hq₀ hl₀ hp₀ hr₀ = μ₀ := by
  let P' : SlicePullback (SSet.const a.base) (SSet.const b.base)
      (SSet.yonedaEquiv.symm ((s.map (discreteArrowCartTarget X)).ofEq
        a.discreteArrowCartTarget_arrowVertex b.discreteArrowCartTarget_arrowVertex).edge) :=
    he.symm ▸ P
  refine (band_comp_eq_marking_iff_slice hc f α β s hs P' i hq₀ hl₀ hp₀ hr₀ p₁ r₁ μ₀ μ₁ hα hβ).trans ?_
  have hTransport : ∀ (e' : Edge a.base b.base) (he' : e' = e)
      (Q : SlicePullback (SSet.const a.base) (SSet.const b.base) (SSet.yonedaEquiv.symm e'.edge))
      (_ : Q = he'.symm ▸ P)
      (k : HomotopyCategory.mk a.sliceVertex ⟶
        HomotopyCategory.mk (Q.functor.app (op ⦋0⦌) b.sliceVertex)) (_ : HEq k ψ),
      k ≫ homotopyCategoryMap Q.functor μ₁ ≫ pullbackConstantSliceMap Q p₁ r₁ hq₀ hl₀ hp₀ hr₀ = μ₀ ↔
        ψ ≫ homotopyCategoryMap P.functor μ₁ ≫ pullbackConstantSliceMap P p₁ r₁ hq₀ hl₀ hp₀ hr₀ = μ₀ := by
    intro e' he' Q hQ k hk
    subst e'
    subst Q
    rw [eq_of_heq hk]
  exact hTransport _ he P' rfl (sliceMapOfEdge s P') hψ

end HigherToposTheory.RelativeBandFunctor
