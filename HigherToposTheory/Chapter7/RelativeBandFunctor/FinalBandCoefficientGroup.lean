module

import all HigherToposTheory.Chapter7.RelativeBandFunctor.FinalBandCoefficient
import HigherToposTheory.Foundations.NaturalMonoidStructures
import HigherToposTheory.Chapter7.BandedGerbeSliceDescent

/-! # The group structure of the coefficient over a final base -/

open CategoryTheory Limits Opposite SSet
open HigherToposTheory.BandedGerbeCompatibility
open LeanFormalizations.Quasicategories (IsFinal)
open scoped Simplicial

universe u

namespace HigherToposTheory.RelativeBandFunctor

noncomputable section

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem isMonHom_finalBandCoefficientIso
    {X : SSet.{u + 1}} [X.Quasicategory] {t : X _⦋0⦌}
    (hX : IsInfinityTopos.{u, u + 1} X) (ht : IsFinal X t)
    [CartesianMonoidalCategory X.HomotopyCategory]
    [CartesianMonoidalCategory (discreteObjectsCategory X)] [BraidedCategory (discreteObjectsCategory X)]
    (A : CommGrp (discreteObjectsCategory X)) :
    let c := finalBandObject hX ht A
    let J := SSet.mapHomotopyCategory
      (simplicialOvercategoryProjection (SSet.const c.base : (Δ[0] : SSet.{u + 1}) ⟶ X))
    let := sliceHomotopyCart hX c.base
    let : J.IsEquivalence :=
      (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
        (finalProjection_categorical (show IsFinal X c.base from ht))).isEquivalence_mapHomotopyCategory
    let : PreservesFiniteProducts J := inferInstance
    let : J.Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
    let : GrpObj (HomotopyCategory.mk c.sliceVertex) := c.sliceGrpObj
    let : PreservesFiniteProducts (discreteObjectsInclusion X) :=
      preservesFiniteProducts_discreteObjectsInclusion hX.connectivityAmbient.admitsFiniteColimits_op
    let : (discreteObjectsInclusion X).Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
    @IsMonHom _ _ _
      (J.obj (HomotopyCategory.mk c.sliceVertex)) ((discreteObjectsInclusion X).obj A.X)
      (J.monObjObj (HomotopyCategory.mk c.sliceVertex)) ((discreteObjectsInclusion X).monObjObj A.X)
      (eqToHom (bandToSource_obj c).symm ≫ (bandToSource_finalBandIso hX ht A).hom) := by
  intro c J
  let := sliceHomotopyCart hX c.base
  let : J.IsEquivalence :=
    (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
      (finalProjection_categorical (show IsFinal X c.base from ht))).isEquivalence_mapHomotopyCategory
  let : PreservesFiniteProducts J := inferInstance
  let : J.Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
  let : GrpObj (HomotopyCategory.mk c.sliceVertex) := c.sliceGrpObj
  let : PreservesFiniteProducts (discreteObjectsInclusion X) :=
    preservesFiniteProducts_discreteObjectsInclusion hX.connectivityAmbient.admitsFiniteColimits_op
  let : (discreteObjectsInclusion X).Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
  let Xt := sliceAt X c.base
  let := discSliceCart hX t
  let := discSliceBraided hX t
  let : Xt.Quasicategory := quasicategory_simplicialOvercategory _
  let : CartesianMonoidalCategory Xt.HomotopyCategory := sliceHomotopyCart hX t
  let : CartesianMonoidalCategory (discreteObjectsCategory Xt) := discSliceCart hX c.base
  let : BraidedCategory (discreteObjectsCategory Xt) := discSliceBraided hX c.base
  let I := discreteObjectsInclusion Xt
  let L := discreteObjectsInclusion X
  let F := finalDiscreteProjection ht
  let : F.IsEquivalence := finalDiscreteProjection_isEquivalence ht
  let : PreservesFiniteProducts F := inferInstance
  let : PreservesFiniteProducts F.inv := inferInstance
  let : F.Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
  let : F.inv.Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
  let : F.Braided := Functor.Braided.ofChosenFiniteProducts _
  let : F.inv.Braided := Functor.Braided.ofChosenFiniteProducts _
  let : PreservesFiniteProducts I :=
    preservesFiniteProducts_discreteObjectsInclusion
      (isInfinityTopos_simplicialOvercategory hX t).connectivityAmbient.admitsFiniteColimits_op
  let : I.Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
  let B := F.inv.mapCommGrp.obj A
  have hGroup : finalBandObjectGroup hX ht A = B := rfl
  have hObj : I.obj B.X = HomotopyCategory.mk c.sliceVertex := by
    rw [← hGroup, ← HomotopyCategory.objEquiv.symm_apply_apply (finalBandObjectGroup hX ht A).X]
    rfl
  let : F.asEquivalence.functor.Braided := inferInstanceAs F.Braided
  let : F.asEquivalence.inverse.Braided := inferInstanceAs F.inv.Braided
  let ε := F.asEquivalence.mapCommGrp.counitIso.app A
  let εMon := ε.hom.hom.hom
  have hε : εMon.hom = F.asEquivalence.counitIso.hom.app A.X := by
    change 𝟙 _ ≫ F.asEquivalence.counitIso.hom.app A.X ≫ 𝟙 _ = _
    simp only [Category.id_comp, Category.comp_id]
  let eIJ : I ⋙ J ≅ F ⋙ L := eqToIso (finalDiscreteProjection_comp_inclusion ht).symm
  let liftIso := ((Functor.mapMonCompIso (F := I) (G := J)).symm.app B.toMon) ≪≫
    ((Functor.mapMonNatIso eIJ).app B.toMon) ≪≫
    ((Functor.mapMonCompIso (F := F) (G := L)).app B.toMon)
  let : GrpObj (I.obj B.X) := I.grpObjObj
  let BMon : MonObj (I.obj B.X) := I.monObjObj B.X
  let cMon : MonObj (HomotopyCategory.mk c.sliceVertex) := c.sliceGrpObj.toMonObj
  have hObjMon : @IsMonHom _ _ _ (I.obj B.X) (HomotopyCategory.mk c.sliceVertex)
      BMon cMon (eqToIso hObj).hom :=
    isMonHom_grpObjOfIso (eqToIso hObj)
  have hInv := @isMonHom_inv_of_iso _ _ _ _ _ BMon cMon (eqToIso hObj) hObjMon
  let mono₀ := @Mon.mk _ _ _ (HomotopyCategory.mk c.sliceVertex) cMon
  let mono₁ := @Mon.mk _ _ _ (I.obj B.X) BMon
  let h₀ : Mon.Hom mono₀ mono₁ := @Mon.Hom.mk _ _ _ mono₀ mono₁ (eqToIso hObj).inv hInv
  let checked := J.mapMon.map h₀ ≫ liftIso.hom ≫ L.mapMon.map εMon
  have hChecked := checked.isMonHom_hom
  have hLift₀ : ((Functor.mapMonCompIso (F := I) (G := J)).symm.app B.toMon).hom.hom =
      𝟙 (J.obj (I.obj B.X)) := rfl
  have hLift₁ : ((Functor.mapMonNatIso eIJ).app B.toMon).hom.hom =
      eqToHom (Functor.congr_obj (finalDiscreteProjection_comp_inclusion ht).symm B.X) := by
    change eIJ.hom.app B.X = _
    exact eqToHom_app (finalDiscreteProjection_comp_inclusion ht).symm B.X
  have hLift₂ : ((Functor.mapMonCompIso (F := F) (G := L)).app B.toMon).hom.hom =
      𝟙 (L.obj (F.obj B.X)) := rfl
  have hLift : liftIso.hom.hom =
      eqToHom (Functor.congr_obj (finalDiscreteProjection_comp_inclusion ht).symm B.X) := by
    simp only [liftIso, Iso.trans_hom, Mon.comp_hom', hLift₀, hLift₁, hLift₂]
    exact (Category.id_comp _).trans (Category.comp_id _)
  have hEq : checked.hom =
      eqToHom (bandToSource_obj c).symm ≫ (bandToSource_finalBandIso hX ht A).hom := by
    simp only [checked, Mon.comp_hom', Functor.mapMon_map_hom, h₀,
      bandToSource_finalBandIso, Iso.trans_hom, eqToIso.hom, eqToIso.inv, Functor.mapIso_hom]
    rw [hε, hLift]
    simp only [Category.id_comp, eqToHom_trans_assoc, eqToHom_refl]
    exact (congrArg (fun u ↦ u ≫ 𝟙 _ ≫ L.map (F.asEquivalence.counitIso.hom.app A.X))
      (J.map_id (HomotopyCategory.mk c.sliceVertex))).trans
      ((Category.id_comp _).trans (Category.id_comp _))

  exact hEq ▸ hChecked

end

end HigherToposTheory.RelativeBandFunctor
