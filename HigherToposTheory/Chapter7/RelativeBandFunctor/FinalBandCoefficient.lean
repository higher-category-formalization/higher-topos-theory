module

import all HigherToposTheory.Chapter6.CechNerveFunctor
import all HigherToposTheory.Chapter6.HomotopyGroupMapLaws
import all HigherToposTheory.Chapter6.TruncatedObjectLocalizations
import all HigherToposTheory.Chapter7.RelativeBandFunctor.BandSource

/-! # The coefficient underlying the fixed band over a final object -/

open CategoryTheory HomotopicalAlgebra Limits Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory.RelativeBandFunctor

noncomputable section

variable {X : SSet.{u + 1}} [X.Quasicategory] {t : X _⦋0⦌}

omit [X.Quasicategory] in
private theorem finalProjection_trivial (ht : IsFinal X t) :
    trivialKanFibrations (simplicialOvercategoryProjection (SSet.const t : (Δ[0] : SSet.{u + 1}) ⟶ X)) :=
  (isFinal_iff_trivialKanFibrations_simplicialOvercategoryProjection t).1 ht

omit [X.Quasicategory] in
private theorem finalProjection_categorical (ht : IsFinal X t) :
    categoricalEquivalences
      (simplicialOvercategoryProjection (SSet.const t : (Δ[0] : SSet.{u + 1}) ⟶ X)) :=
  categoricalEquivalence_of_rlp_monomorphisms
    (by simpa only [SSet.rlp_monomorphisms] using finalProjection_trivial ht)

private def finalDiscreteProjection (ht : IsFinal X t) :
    discreteObjectsCategory (sliceAt X t) ⥤ discreteObjectsCategory X :=
  SSet.mapHomotopyCategory (truncatedObjectsMap
    (simplicialOvercategoryProjection (SSet.const t)) 0 (fun v hv ↦
      (isTruncatedObject_iff_of_categoricalEquivalence (finalProjection_categorical ht) v).2 hv))

private theorem finalDiscreteProjection_isEquivalence (ht : IsFinal X t) :
    (finalDiscreteProjection ht).IsEquivalence := by
  let Q := simplicialOvercategoryProjection (SSet.const t : (Δ[0] : SSet.{u + 1}) ⟶ X)
  let : (sliceAt X t).Quasicategory := quasicategory_simplicialOvercategory _
  have htriv := trivialKanFibrations_fullSubcategory_of_iff (q := Q) (finalProjection_trivial ht)
    (truncatedObjectProperty 0 (sliceAt X t)) (truncatedObjectProperty 0 X)
    (fun v ↦ (isTruncatedObject_iff_of_categoricalEquivalence
      (k := 0) (finalProjection_categorical ht) v).symm)
  have hcat := categoricalEquivalence_of_rlp_monomorphisms
    (by simpa only [SSet.rlp_monomorphisms] using htriv)
  change categoricalEquivalences (truncatedObjectsMap Q 0 (fun v hv ↦
    (isTruncatedObject_iff_of_categoricalEquivalence
      (k := 0) (finalProjection_categorical ht) v).2 hv)) at hcat
  exact (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
    hcat).isEquivalence_mapHomotopyCategory

private theorem finalDiscreteProjection_comp_inclusion (ht : IsFinal X t) :
    finalDiscreteProjection ht ⋙ discreteObjectsInclusion X =
      discreteObjectsInclusion (sliceAt X t) ⋙
        SSet.mapHomotopyCategory (simplicialOvercategoryProjection (SSet.const t)) := by
  unfold finalDiscreteProjection discreteObjectsInclusion
  rw [← mapHomotopyCategory_comp_law, ← mapHomotopyCategory_comp_law, truncatedObjectsMap_ι]

set_option maxHeartbeats 700000 in
set_option backward.isDefEq.respectTransparency false in
private def bandToSource_finalBandIso (hX : IsInfinityTopos.{u, u + 1} X) (ht : IsFinal X t)
    [CartesianMonoidalCategory (discreteObjectsCategory X)] [BraidedCategory (discreteObjectsCategory X)]
    (A : CommGrp (discreteObjectsCategory X)) :
    (bandToSource hX).obj (finalBandObject hX ht A) ≅ (discreteObjectsInclusion X).obj A.X := by
  let c := finalBandObject hX ht A
  let J := SSet.mapHomotopyCategory
    (simplicialOvercategoryProjection (SSet.const t : (Δ[0] : SSet.{u + 1}) ⟶ X))
  let F := finalDiscreteProjection ht
  let : F.IsEquivalence := finalDiscreteProjection_isEquivalence ht
  let := discSliceCart hX t
  let := discSliceBraided hX t
  let : PreservesFiniteProducts F.inv := inferInstance
  let : F.inv.Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
  let : F.inv.Braided := Functor.Braided.ofChosenFiniteProducts _
  let B := F.inv.mapCommGrp.obj A
  have hGroup : finalBandObjectGroup hX ht A = B := rfl
  have hObj : (discreteObjectsInclusion (sliceAt X t)).obj B.X = HomotopyCategory.mk c.sliceVertex := by
    rw [← hGroup]
    rw [← HomotopyCategory.objEquiv.symm_apply_apply (finalBandObjectGroup hX ht A).X]
    rfl
  have hComp := Functor.congr_obj (finalDiscreteProjection_comp_inclusion ht) B.X
  exact eqToIso (bandToSource_obj c) ≪≫ eqToIso (congrArg J.obj hObj.symm) ≪≫
    eqToIso hComp.symm ≪≫ (discreteObjectsInclusion X).mapIso (F.asEquivalence.counitIso.app A.X)

end

end HigherToposTheory.RelativeBandFunctor
