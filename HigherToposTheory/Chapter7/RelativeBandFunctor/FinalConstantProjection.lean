module

import all HigherToposTheory.Chapter7.RelativeBandFunctor.FinalBandCoefficient
import all HigherToposTheory.Chapter7.BandedGerbeSliceDescent
import HigherToposTheory.Foundations.NaturalMonoidStructures

/-! # Projecting a constant coefficient from the slice over a final object -/

open CategoryTheory Limits Opposite SSet
open CartesianMonoidalCategory
open HigherToposTheory.BandedGerbeCompatibility HigherToposTheory.BandedGerbeSliceDescent
open LeanFormalizations.Quasicategories (IsFinal)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory.RelativeBandFunctor

variable {X : SSet.{u + 1}} [X.Quasicategory] {t A : X _⦋0⦌}

private noncomputable def sliceCoefficientProjection
    {q : simplicialJoin (Δ[0] : SSet.{u + 1}) twoPoints ⟶ X}
    (p : Edge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ q)) t)
    (r : Edge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ q)) A) :
    HomotopyCategory.mk ((simplicialOvercategoryProjection (SSet.const t)).app (op ⦋0⦌)
      (overcategoryVertex p)) ⟶ HomotopyCategory.mk A :=
  eqToHom (congrArg HomotopyCategory.mk (simplicialOvercategoryProjection_overcategoryVertex p)) ≫ homMk r

set_option maxHeartbeats 550000 in
set_option backward.isDefEq.respectTransparency false in
private theorem isIso_sliceCoefficientProjection_of_final
    (hX : IsInfinityTopos.{u, u + 1} X) (ht : IsFinal X t)
    {q : simplicialJoin (Δ[0] : SSet.{u + 1}) twoPoints ⟶ X}
    (hq : simplicialJoinInr _ _ ≫ q = coprod.desc (SSet.const t) (SSet.const A))
    (hl : IsLimitDiagram q)
    {p : Edge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ q)) t}
    {r : Edge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ q)) A}
    (hp : SSet.yonedaEquiv.symm p.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ q)
    (hr : SSet.yonedaEquiv.symm r.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ q) :
    IsIso (sliceCoefficientProjection p r) := by
  let : (sliceAt X t).Quasicategory := quasicategory_simplicialOvercategory _
  obtain ⟨P⟩ := nonempty_slicePullback hX.connectivityAmbient.isCartesianFibration (Edge.id t)
  let Z := overcategoryVertex p
  have hId := idIso_projection_eq_edge P Z
  have : IsIso (homMk (P.edge Z)) := by rw [← hId]; infer_instance
  have : IsIso (homMk (P.edge Z) ≫ sliceCoefficientProjection p r) :=
    isIso_pullbackConstantSliceAtFinal ht P hq hl hp hr
  exact IsIso.of_isIso_comp_left (homMk (P.edge Z)) (sliceCoefficientProjection p r)

set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency false in
private theorem isMonHom_sliceCoefficientProjection_of_final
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
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ q) :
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
    @IsMonHom _ _ _ (J.obj Z) (HomotopyCategory.mk A) (J.monObjObj Z) _ (sliceCoefficientProjection p r) := by
  intro J Z
  let := sliceHomotopyCart hX t
  let : J.IsEquivalence :=
    (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
      (finalProjection_categorical ht)).isEquivalence_mapHomotopyCategory
  let : PreservesFiniteProducts J := inferInstance
  let : J.Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
  let : GrpObj Z := constantSliceGrpObj hq hl hp hr
  have : IsIso (sliceCoefficientProjection p r) := isIso_sliceCoefficientProjection_of_final hX ht hq hl hp hr
  let k : J.obj Z ≅ HomotopyCategory.mk A := asIso (sliceCoefficientProjection p r)
  exact isMonHom_of_map_fst_mul_snd J k
    (constantSliceGrpObj_mul_comp hq hl hp hr (fst Z Z) (snd Z Z))

end HigherToposTheory.RelativeBandFunctor
