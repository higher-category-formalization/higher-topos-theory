module

import all HigherToposTheory.Chapter7.HypercoverPointedSource.StrictKanSlice
import all HigherToposTheory.Chapter5.SmallKanColimitSubdiagrams
import all LeanFormalizations.Quasicategories.SectionSpaceRestriction
import all HigherToposTheory.Chapter6.SpacesDescent.BifibrantSliceMappingComparison
import all HigherToposTheory.Chapter1.EnrichedDiagramHomotopyEvaluation

/-! The strict mapping objects at the literal Kan points are lifted
restrictions along their maps from the standard point. -/

open CategoryTheory Limits Opposite MonoidalCategory MonoidalClosed SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open BifibrantSliceNerve EnrichedFunctorCategory BifibrantSliceMappingComparison

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 130000

private def strictKanPoint {Y : KanCat.{u}} (f : onePointSpace.{u} ⟶ Y) :
    strictPointedKan.{u} :=
  let a : KOp.{u} := op Y
  let i : (𝟙_ SSet.{u+1}) ⟶ (a ⟶[SSet.{u+1}] kPoint.{u}) :=
    (Functor.Monoidal.εIso L).hom ≫ L.map (eHomEquiv SSet.{u} (C := KanCat.{u}ᵒᵖ) f.op)
  Over.mk (ForgetEnrichment.homOf SSet.{u+1} i)

private theorem strictKanPoint_slicePoint {Y : KanCat.{u}} (f : onePointSpace.{u} ⟶ Y) :
    strictSlicePoint kPoint (strictKanPoint f) =
      (Functor.Monoidal.εIso L).hom ≫ L.map (eHomEquiv SSet.{u} (C := KanCat.{u}ᵒᵖ) f.op) := by
  change ForgetEnrichment.homTo SSet.{u+1} (ForgetEnrichment.homOf SSet.{u+1} _) = _
  exact ForgetEnrichment.homTo_homOf _ _

private theorem strictKanPoint_readback {Y : KanCat.{u}} (f : onePointSpace.{u} ⟶ Y) :
    pointOfStrictSlice (strictKanPoint f) = f := by
  apply Quiver.Hom.op_inj
  change (eHomEquiv SSet.{u} (C := KanCat.{u}ᵒᵖ)).symm
    (fullyFaithfulSSetULift.preimage ((Functor.Monoidal.εIso L).inv ≫
      strictSlicePoint kPoint (strictKanPoint f))) = f.op
  rw [strictKanPoint_slicePoint, Iso.inv_hom_id_assoc, Functor.FullyFaithful.preimage_map]
  exact (eHomEquiv SSet.{u} (C := KanCat.{u}ᵒᵖ)).symm_apply_apply f.op

private theorem onePointChart {Y : KanCat.{u}} (y : Y.obj _⦋0⦌) :
    unitToPoint.{u}.hom ≫ SSet.const y = (pointHom y).hom := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro x
  rfl

private theorem strictKanPoint_to_standard_point {Y : KanCat.{u}} (y : Y.obj _⦋0⦌) :
    (Functor.Monoidal.εIso L).hom ≫ L.map (unitToPoint.{u}.hom ≫
      functionSpaceDiagramPoint ((pointHom y).hom)) =
        strictSlicePoint kPoint (strictKanPoint (pointHom y)) := by
  rw [strictKanPoint_slicePoint]
  exact congrArg (fun g => (Functor.Monoidal.εIso L).hom ≫ L.map g)
    (unitToPoint_point ((pointHom y).hom))

private def exponentPointIso (Y : SSet.{u}) :
    (ihom (𝟙_ SSet.{u})).obj Y ≅ (ihom (Δ[0] : SSet.{u})).obj Y where
  hom := (MonoidalClosed.pre unitToPoint.inv).app Y
  inv := (MonoidalClosed.pre unitToPoint.hom).app Y
  hom_inv_id := by
    rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, Iso.hom_inv_id, MonoidalClosed.pre_id]
    rfl
  inv_hom_id := by
    rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, Iso.inv_hom_id, MonoidalClosed.pre_id]
    rfl

private theorem exponentPointIso_restrict {Y Z : KanCat.{u}} (y : Y.obj _⦋0⦌) :
    (MonoidalClosed.pre ((pointHom y).hom)).app Z.obj ≫ (exponentPointIso Z.obj).hom =
      (MonoidalClosed.pre (SSet.const y : (Δ[0] : SSet.{u}) ⟶ Y.obj)).app Z.obj := by
  change _ ≫ (MonoidalClosed.pre unitToPoint.inv).app _ = _
  rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, ← onePointChart y, Iso.inv_hom_id_assoc]

private theorem exponentPointIso_point {Z : KanCat.{u}} (z : Z.obj _⦋0⦌) :
    functionSpaceDiagramPoint ((pointHom z).hom) ≫ (exponentPointIso Z.obj).hom =
      functionSpaceDiagramPoint (SSet.const z : (Δ[0] : SSet.{u}) ⟶ Z.obj) := by
  change _ ≫ (MonoidalClosed.pre unitToPoint.inv).app _ = _
  rw [functionSpaceDiagramPoint_pre, ← onePointChart z, Iso.inv_hom_id_assoc]

private abbrev originallyPointed {Y : KanCat.{u}} (y : Y.obj _⦋0⦌) :=
  strictKanPoint (pointHom y)

private abbrev pointDomainIso :=
  (Functor.Monoidal.εIso L.{u}) ≪≫ L.{u}.mapIso unitToPoint.{u}

private theorem originallyPointed_restrict {Y Z : KanCat.{u}} (y : Y.obj _⦋0⦌)
    (z : Z.obj _⦋0⦌) :
    enrichedHomPostcompose (originallyPointed z).left (strictSlicePoint kPoint (originallyPointed y)) ≫
        (L.mapIso (exponentPointIso Z.obj)).hom =
      L.map ((MonoidalClosed.pre (SSet.const y : (Δ[0] : SSet.{u}) ⟶ Y.obj)).app Z.obj) := by
  rw [strictPointedKan_postcompose, strictKanPoint_readback]
  exact (L.map_comp _ _).symm.trans (congrArg L.map (exponentPointIso_restrict y))

private theorem originallyPointed_point {Z : KanCat.{u}} (z : Z.obj _⦋0⦌) :
    strictSlicePoint kPoint (originallyPointed z) ≫ (L.mapIso (exponentPointIso Z.obj)).hom =
      pointDomainIso.hom ≫ L.map (functionSpaceDiagramPoint (SSet.const z : (Δ[0] : SSet.{u}) ⟶ Z.obj)) := by
  rw [← strictKanPoint_to_standard_point]
  let E := (Functor.Monoidal.εIso L).hom
  let k := unitToPoint.{u}.hom
  let b := functionSpaceDiagramPoint ((pointHom z).hom)
  let i := (exponentPointIso Z.obj).hom
  let b' := functionSpaceDiagramPoint (SSet.const z : (Δ[0] : SSet.{u}) ⟶ Z.obj)
  change (E ≫ L.map (k ≫ b)) ≫ L.map i = (E ≫ L.map k) ≫ L.map b'
  calc
    _ = E ≫ L.map ((k ≫ b) ≫ i) :=
      (Category.assoc _ _ _).trans (congrArg (E ≫ ·) (L.map_comp (k ≫ b) i).symm)
    _ = E ≫ L.map (k ≫ b') :=
      congrArg (fun f => E ≫ L.map f) ((Category.assoc _ _ _).trans
        (congrArg (k ≫ ·) (exponentPointIso_point z)))
    _ = _ := by rw [L.map_comp, Category.assoc]

private abbrev strictRestriction {Y Z : KanCat.{u}} (y : Y.obj _⦋0⦌) (z : Z.obj _⦋0⦌) :=
  enrichedHomPostcompose (originallyPointed z).left (strictSlicePoint kPoint (originallyPointed y))

private abbrev strictTargetPoint {Z : KanCat.{u}} (z : Z.obj _⦋0⦌) :=
  strictSlicePoint kPoint (originallyPointed z)

private abbrev standardRestriction {Y : KanCat.{u}} (y : Y.obj _⦋0⦌) (Z : KanCat.{u}) :=
  (MonoidalClosed.pre (SSet.const y : (Δ[0] : SSet.{u}) ⟶ Y.obj)).app Z.obj

private abbrev standardTargetPoint {Z : KanCat.{u}} (z : Z.obj _⦋0⦌) :=
  functionSpaceDiagramPoint (SSet.const z : (Δ[0] : SSet.{u}) ⟶ Z.obj)

private theorem liftedStandardRestriction_pullback {Y Z : KanCat.{u}} (y : Y.obj _⦋0⦌) (z : Z.obj _⦋0⦌) :
    IsPullback (L.map (pullback.fst (standardRestriction y Z) (standardTargetPoint z)))
      (L.map (pullback.snd (standardRestriction y Z) (standardTargetPoint z)))
      (L.map (standardRestriction y Z)) (L.map (standardTargetPoint z)) := by
  let : PreservesLimitsOfShape WalkingCospan L := by unfold L SSet.uliftFunctor; infer_instance
  exact L.map_isPullback (IsPullback.of_hasPullback _ _)

private theorem strictRestriction_pullback {Y Z : KanCat.{u}} (y : Y.obj _⦋0⦌) (z : Z.obj _⦋0⦌) :
    IsPullback (pullback.fst (strictRestriction y z) (strictTargetPoint z))
      (pullback.snd (strictRestriction y z) (strictTargetPoint z) ≫ pointDomainIso.hom)
      (L.map (standardRestriction y Z)) (L.map (standardTargetPoint z)) :=
  (IsPullback.of_hasPullback _ _).of_iso (Iso.refl _) (Iso.refl _) pointDomainIso
    (L.mapIso (exponentPointIso Z.obj)) (by simp) (by simp)
    ((originallyPointed_restrict y z).trans (Category.id_comp _).symm)
    (originallyPointed_point z)

/-- The strict pointed mapping object, in the original opposite
enrichment, is the lifted fibre of restriction at the exact vertices. -/
def originalPointedKanFiberIso {Y Z : KanCat.{u}} (y : Y.obj _⦋0⦌) (z : Z.obj _⦋0⦌) :
    (originallyPointed z ⟶[SSet.{u+1}] originallyPointed y) ≅
      L.obj (simplicialRestrictionFiber (SSet.const y : (Δ[0] : SSet.{u}) ⟶ Y.obj) (SSet.const z)) :=
  (strictRestriction_pullback y z).isoPullback ≪≫ (liftedStandardRestriction_pullback y z).isoPullback.symm

theorem originalPointedKanFiberIso_fst {Y Z : KanCat.{u}} (y : Y.obj _⦋0⦌) (z : Z.obj _⦋0⦌) :
    (originalPointedKanFiberIso y z).hom ≫ L.map (pullback.fst _ _) =
      pullback.fst (strictRestriction y z) (strictTargetPoint z) := by
  change ((strictRestriction_pullback y z).isoPullback.hom ≫
      (liftedStandardRestriction_pullback y z).isoPullback.inv) ≫
      L.map (pullback.fst (standardRestriction y Z) (standardTargetPoint z)) = _
  rw [Category.assoc, IsPullback.isoPullback_inv_fst, IsPullback.isoPullback_hom_fst]

end
end HigherToposTheory.HoyoisEquivalenceRecognition
