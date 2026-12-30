module

import all HigherToposTheory.Chapter7.RelativeBandFunctor.FinalConstantProjection

/-! # The constant presentation of the final band coefficient -/

open CategoryTheory Limits Opposite SSet
open HigherToposTheory.BandedGerbeCompatibility
open LeanFormalizations.Quasicategories (IsFinal)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory.RelativeBandFunctor

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
private theorem exists_finalSliceConstantIso
    {X : SSet.{u + 1}} [X.Quasicategory] {t A : X _⦋0⦌}
    (hX : IsInfinityTopos.{u, u + 1} X) (ht : IsFinal X t)
    [CartesianMonoidalCategory X.HomotopyCategory] [GrpObj (HomotopyCategory.mk A)]
    {q : simplicialJoin (Δ[0] : SSet.{u + 1}) twoPoints ⟶ X}
    (hq : simplicialJoinInr _ _ ≫ q = coprod.desc (SSet.const t) (SSet.const A))
    (hl : IsLimitDiagram q)
    {p : Edge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ q)) t}
    {r : Edge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ q)) A}
    (hp : SSet.yonedaEquiv.symm p.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ q)
    (hr : SSet.yonedaEquiv.symm r.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ q)
    {V : (sliceAt X t).HomotopyCategory}
    (η : (SSet.mapHomotopyCategory (simplicialOvercategoryProjection
      (SSet.const t : (Δ[0] : SSet.{u + 1}) ⟶ X))).obj V ≅ HomotopyCategory.mk A) :
    let J := SSet.mapHomotopyCategory
      (simplicialOvercategoryProjection (SSet.const t : (Δ[0] : SSet.{u + 1}) ⟶ X))
    let Z := HomotopyCategory.mk (overcategoryVertex p)
    letI := sliceHomotopyCart hX t
    letI : J.IsEquivalence :=
      (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
        (finalProjection_categorical ht)).isEquivalence_mapHomotopyCategory
    letI : PreservesFiniteProducts J := inferInstance
    letI : J.Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
    letI : GrpObj Z := constantSliceGrpObj hq hl hp hr
    ∀ (Vgrp : GrpObj V)
        (_ : @IsMonHom _ _ _ (J.obj V) (HomotopyCategory.mk A)
          (@Functor.monObjObj _ _ _ _ _ _ J _ V Vgrp.toMonObj) _ η.hom),
      ∃ i : V ≅ Z, @IsMonHom _ _ _ V Z Vgrp.toMonObj _ i.hom ∧
        J.map i.hom ≫ sliceCoefficientProjection p r = η.hom := by
  intro J Z Vgrp hη
  let := sliceHomotopyCart hX t
  let : J.IsEquivalence :=
    (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
      (finalProjection_categorical ht)).isEquivalence_mapHomotopyCategory
  let : PreservesFiniteProducts J := inferInstance
  let : J.Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
  let : GrpObj Z := constantSliceGrpObj hq hl hp hr
  let : GrpObj V := Vgrp
  have : IsIso (sliceCoefficientProjection p r) := isIso_sliceCoefficientProjection_of_final hX ht hq hl hp hr
  have hk : @IsMonHom _ _ _ (J.obj Z) (HomotopyCategory.mk A) (J.monObjObj Z) _
      (sliceCoefficientProjection p r) := isMonHom_sliceCoefficientProjection_of_final hX ht hq hl hp hr
  let ηMon : J.mapMon.obj (Mon.mk V) ≅ Mon.mk (HomotopyCategory.mk A) :=
    @Mon.mkIso' _ _ _ _ _ (J.monObjObj V) _ η hη
  let kMon : J.mapMon.obj (Mon.mk Z) ≅ Mon.mk (HomotopyCategory.mk A) :=
    @Mon.mkIso' _ _ _ _ _ (J.monObjObj Z) _ (asIso (sliceCoefficientProjection p r)) hk
  let Jm := (Functor.FullyFaithful.ofFullyFaithful J).mapMon
  let iMon := Jm.preimageIso (ηMon ≪≫ kMon.symm)
  let i := (Mon.forget _).mapIso iMon
  have hi : J.map i.hom = η.hom ≫ (asIso (sliceCoefficientProjection p r)).inv :=
    congrArg Mon.Hom.hom (Jm.map_preimage (ηMon ≪≫ kMon.symm).hom)
  refine ⟨i, iMon.hom.isMonHom_hom, ?_⟩
  rw [hi, Category.assoc]
  exact (congrArg (η.hom ≫ ·) (asIso (sliceCoefficientProjection p r)).inv_hom_id).trans
    (Category.comp_id _)

end HigherToposTheory.RelativeBandFunctor
