module

import all HigherToposTheory.Chapter7.RelativeBandFunctor.BandMarkEquationOverEdge
import all HigherToposTheory.Chapter7.RelativeBandFunctor.Classifier
import all HigherToposTheory.Chapter7.RelativeBandFunctor.BandSource
import HigherToposTheory.Chapter7.BandedGerbeCompatibility

/-! # The marking equation for the canonical classifier -/

open CategoryTheory Limits Opposite SSet
open HigherToposTheory.BandedGerbeCompatibility HigherToposTheory.GerbeCohomologyClassification
open LeanFormalizations.Quasicategories (IsFinal exists_edge_of_homotopyCategory_hom)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory.RelativeBandFunctor

set_option maxHeartbeats 900000 in
set_option backward.isDefEq.respectTransparency false in
private theorem classifierMap_comp_eq_marking_iff_slice {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) (m : ℕ)
    {f g : (unbandedGerbes X (m + 2) : SSet.{u + 1}) _⦋0⦌} (s : Edge f g)
    {c : RelativeBand hX} (hc : IsFinal X c.base) :
    let D_f := gerbeBandDescentData hX m f
    let D_g := gerbeBandDescentData hX m g
    let e := s.map (unbandedGerbesTarget X (m + 2))
    ∀ (P : SlicePullback (SSet.const D_f.band.base) (SSet.const D_g.band.base)
        (SSet.yonedaEquiv.symm e.edge)) (α : D_f.band ⟶ c) (β : D_g.band ⟶ c)
    {A : X _⦋0⦌} (i : (bandToSource hX).obj c ≅ HomotopyCategory.mk A)
    {q₀ q₁ : simplicialJoin (Δ[0] : SSet.{u + 1}) twoPoints ⟶ X}
    (hq₀ : simplicialJoinInr _ _ ≫ q₀ = coprod.desc (SSet.const D_f.band.base) (SSet.const A))
    (hl₀ : IsLimitDiagram q₀)
    {p₀ : Edge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ q₀)) D_f.band.base}
    {r₀ : Edge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ q₀)) A}
    (hp₀ : SSet.yonedaEquiv.symm p₀.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ q₀)
    (hr₀ : SSet.yonedaEquiv.symm r₀.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ q₀)
    (p₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ q₁)) D_g.band.base)
    (r₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ q₁)) A)
    (μ₀ : HomotopyCategory.mk D_f.band.sliceVertex ⟶ HomotopyCategory.mk (overcategoryVertex p₀))
    (μ₁ : HomotopyCategory.mk D_g.band.sliceVertex ⟶ HomotopyCategory.mk (overcategoryVertex p₁))
    (_hα : eqToHom (bandToSource_obj D_f.band).symm ≫ (bandToSource hX).map α ≫ i.hom =
      homotopyCategoryMap (simplicialOvercategoryProjection (SSet.const D_f.band.base)) μ₀ ≫
        eqToHom (congrArg HomotopyCategory.mk
          (simplicialOvercategoryProjection_overcategoryVertex p₀)) ≫ homMk r₀)
    (_hβ : eqToHom (bandToSource_obj D_g.band).symm ≫ (bandToSource hX).map β ≫ i.hom =
      homotopyCategoryMap (simplicialOvercategoryProjection (SSet.const D_g.band.base)) μ₁ ≫
        eqToHom (congrArg HomotopyCategory.mk
          (simplicialOvercategoryProjection_overcategoryVertex p₁)) ≫ homMk r₁),
    (relativeBandHomotopyFunctor hX m).map (homMk s) ≫ β = α ↔
      relativeBandSliceMap hX m s P ≫ homotopyCategoryMap P.functor μ₁ ≫ pullbackConstantSliceMap P p₁ r₁ hq₀ hl₀ hp₀ hr₀ = μ₀ := by
  intro D_f D_g e P α β A i q₀ q₁ hq₀ hl₀ p₀ r₀ hp₀ hr₀ p₁ r₁ μ₀ μ₁ hα hβ
  rw [relativeBandHomotopyFunctor_map]
  exact band_comp_eq_marking_iff_reindexedSlice hc (relativeBandMapOfEdge hX m s) α β
    (relativeBandEdgeOfEdge hX m s) rfl e (relativeBandEdgeOfEdge_target hX m s)
    P (relativeBandSliceMap hX m s P) (sliceMapOfEdge_relativeBandEdgeOfEdge hX m s P)
    i hq₀ hl₀ hp₀ hr₀ p₁ r₁ μ₀ μ₁ hα hβ

end HigherToposTheory.RelativeBandFunctor
