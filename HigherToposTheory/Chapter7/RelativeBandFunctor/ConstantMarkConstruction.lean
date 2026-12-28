module

import all HigherToposTheory.Chapter7.RelativeBandFunctor.BandMarkConstruction
import all HigherToposTheory.Chapter7.RelativeBandFunctor.FinalConstantProjection

/-! # Realizing the constant marking by a relative band morphism -/

open CategoryTheory Limits Opposite SSet
open HigherToposTheory.BandedGerbeCompatibility HigherToposTheory.BandedGerbeSliceDescent
open LeanFormalizations.Quasicategories (exists_edge_of_homotopyCategory_hom)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory.RelativeBandFunctor

set_option maxHeartbeats 950000 in
set_option backward.isDefEq.respectTransparency false in
private theorem exists_bandMark_of_constantSlice
    {X : SSet.{u + 1}} [X.Quasicategory] {hX : IsInfinityTopos.{u, u + 1} X}
    (a c : RelativeBand hX) (bang : Edge a.base c.base)
    (P : SlicePullback (SSet.const a.base) (SSet.const c.base) (SSet.yonedaEquiv.symm bang.edge))
    {A : X _⦋0⦌} (η : (bandToSource hX).obj c ≅ HomotopyCategory.mk A)
    {q₀ q₁ : simplicialJoin (Δ[0] : SSet.{u + 1}) twoPoints ⟶ X}
    (hq₀ : simplicialJoinInr _ _ ≫ q₀ = coprod.desc (SSet.const a.base) (SSet.const A))
    (hl₀ : IsLimitDiagram q₀)
    {p₀ : Edge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ q₀)) a.base}
    {r₀ : Edge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ q₀)) A}
    (hp₀ : SSet.yonedaEquiv.symm p₀.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ q₀)
    (hr₀ : SSet.yonedaEquiv.symm r₀.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ q₀)
    (p₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ q₁)) c.base)
    (r₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ q₁)) A)
    (i : HomotopyCategory.mk c.sliceVertex ≅ HomotopyCategory.mk (overcategoryVertex p₁))
    (hi : homotopyCategoryMap (simplicialOvercategoryProjection (SSet.const c.base)) i.hom ≫
      sliceCoefficientProjection p₁ r₁ = eqToHom (bandToSource_obj c).symm ≫ η.hom)
    (β : HomotopyCategory.mk a.sliceVertex ≅ HomotopyCategory.mk (overcategoryVertex p₀))
    (hθIso : IsIso (pullbackConstantSliceMap P p₁ r₁ hq₀ hl₀ hp₀ hr₀))
    (hMon :
      letI := sliceHomotopyCart hX a.base
      letI := sliceHomotopyCart hX c.base
      letI : PreservesFiniteProducts (SSet.mapHomotopyCategory P.functor) :=
        preservesFiniteProducts_slicePullbackFunctor hX P
      letI : (SSet.mapHomotopyCategory P.functor).Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
      letI := a.sliceGrpObj
      letI := c.sliceGrpObj
      @IsMonHom _ _ _ _ _ a.sliceGrpObj.toMonObj
        ((SSet.mapHomotopyCategory P.functor).monObjObj (HomotopyCategory.mk c.sliceVertex)) (β.hom ≫
        (asIso (pullbackConstantSliceMap P p₁ r₁ hq₀ hl₀ hp₀ hr₀)).inv ≫
        ((SSet.mapHomotopyCategory P.functor).mapIso i).inv)) :
    ∃ μ : a ⟶ c,
      eqToHom (bandToSource_obj a).symm ≫ (bandToSource hX).map μ ≫ η.hom =
        homotopyCategoryMap (simplicialOvercategoryProjection (SSet.const a.base)) β.hom ≫
          sliceCoefficientProjection p₀ r₀ := by
  let J₀ : sliceAt X a.base ⟶ X := simplicialOvercategoryProjection (SSet.const a.base)
  let J₁ : sliceAt X c.base ⟶ X := simplicialOvercategoryProjection (SSet.const c.base)
  let F := SSet.mapHomotopyCategory P.functor
  let K := SSet.mapHomotopyCategory J₀
  let θ := pullbackConstantSliceMap P p₁ r₁ hq₀ hl₀ hp₀ hr₀
  let e := F.mapIso i ≪≫ asIso θ
  let φ := β ≪≫ e.symm
  have he : K.map e.hom ≫ sliceCoefficientProjection p₀ r₀ =
      homMk (P.edge c.sliceVertex) ≫ eqToHom (bandToSource_obj c).symm ≫ η.hom := by
    let : (sliceAt X c.base).Quasicategory := quasicategory_simplicialOvercategory _
    obtain ⟨w, hw⟩ := exists_edge_of_homotopyCategory_hom i.hom
    have hNat : K.map (F.map i.hom) ≫ homMk (P.edge (overcategoryVertex p₁)) =
        homMk (P.edge c.sliceVertex) ≫ homotopyCategoryMap J₁ i.hom := by
      rw [← hw]
      exact (P.homMk_edge_naturality w).symm
    have hCoef : K.map θ ≫ sliceCoefficientProjection p₀ r₀ =
        homMk (P.edge (overcategoryVertex p₁)) ≫ sliceCoefficientProjection p₁ r₁ :=
      sliceSourceHom_pullbackConstantSliceMap_comp P p₁ r₁ hq₀ hl₀ hp₀ hr₀
    change K.map (F.map i.hom ≫ θ) ≫ _ = _
    rw [Functor.map_comp, Category.assoc, hCoef, ← Category.assoc (K.map (F.map i.hom)),
      hNat, Category.assoc, hi]
  obtain ⟨μ, hμ⟩ := exists_bandMap_of_sliceMonIso bang P φ.hom φ.isIso_hom hMon
  refine ⟨μ, ?_⟩
  calc
    _ = (eqToHom (bandToSource_obj a).symm ≫ (bandToSource hX).map μ ≫
        eqToHom (bandToSource_obj c)) ≫ (eqToHom (bandToSource_obj c).symm ≫ η.hom) := by
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    _ = (K.map φ.hom ≫ homMk (P.edge c.sliceVertex)) ≫
        (eqToHom (bandToSource_obj c).symm ≫ η.hom) := by
      rw [hμ]
      rfl
    _ = K.map φ.hom ≫ (K.map e.hom ≫ sliceCoefficientProjection p₀ r₀) := by
      rw [Category.assoc, he]
    _ = _ := by
      rw [← Category.assoc, ← K.map_comp]
      change K.map ((β.hom ≫ e.inv) ≫ e.hom) ≫ _ = _
      rw [Category.assoc, e.inv_hom_id, Category.comp_id]
      rfl

end HigherToposTheory.RelativeBandFunctor
