module

import all HigherToposTheory.Chapter4.OriginalThinConeRecognition
import all HigherToposTheory.Chapter4.OriginalConeReplay.NativeRepresentableYoneda
import all HigherToposTheory.Chapter4.OriginalConeReplay.OriginalConeLegData
import HigherToposTheory.Chapter3.EnrichedModel.EnrichedGenerators

/-!
The original diagram and apex stay fixed while the nonidentity leg varies.
The points prescribed for the transformation distinguish the two legs.
-/

open CategoryTheory EnrichedCategory EnrichedOrdinaryCategory MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (toUnit)
open HigherToposTheory
open HigherToposTheory.EnrichedModel
open LeanFormalizations.Quasicategories.EnrichedOver (constant)
open scoped Simplicial

noncomputable section

local instance (priority := 2000) :
    EnrichedCategory SSet.{0} SSet.{0} := MonoidalClosed.enrichedCategorySelf SSet.{0}

local instance (priority := 2000) :
    EnrichedOrdinaryCategory SSet.{0} SSet.{0} := MonoidalClosed.enrichedOrdinaryCategorySelf SSet.{0}


private abbrev TwoPoints : SSet.{0} := (SimplicialObject.const (Type 0)).obj Bool
private abbrev Shape := ForgetEnrichment SSet.{0} (point.{0} SSet.{0})
private abbrev Target := ForgetEnrichment SSet.{0} (WalkingArrow.Obj.{0} TwoPoints)
private abbrev source : Target := ForgetEnrichment.of SSet.{0} WalkingArrow.Obj.source
private abbrev apex : Target := ForgetEnrichment.of SSet.{0} WalkingArrow.Obj.target
private abbrev diagram : EnrichedFunctor SSet.{0} Shape Target := constant SSet.{0} Shape source

private def movingLeg (b : Bool) : 𝟙_ SSet.{0} ⟶ (source ⟶[SSet.{0}] apex) :=
  { app := fun _ ↦ ↾fun _ ↦ b
    naturality := fun _ _ _ ↦ rfl }

private def movingCocone (b : Bool) : StrictEnrichedCocone diagram where
  pt := apex
  leg _ := movingLeg b
  compatibility x y := by
    let g := (eHomEquiv SSet.{0}).symm (movingLeg b)
    have h := toUnit_eHomEquiv_tensorHom_comp_eComp (V := SSet.{0})
      (X := (x ⟶[SSet.{0}] y)) (Y := 𝟙_ SSet.{0}) (𝟙 source) g
    have hu : toUnit (𝟙_ SSet.{0}) = 𝟙 _ := CartesianMonoidalCategory.isTerminalTensorUnit.hom_ext _ _
    rw [hu, Category.id_comp, Category.id_comp, Equiv.apply_symm_apply] at h
    exact h

private abbrev movingIndex : Shapeᵒᵖ := op (PUnit.unit : Shape)

set_option quotPrecheck false in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1100000 in
theorem movingLegsGiveDistinctOriginalPoints :
    (movingCocone true).originalRepresentableLegPoint movingIndex ≠
      (movingCocone false).originalRepresentableLegPoint movingIndex := by
  intro h
  unfold StrictEnrichedCocone.originalRepresentableLegPoint at h
  let B := NativeCoherentOpposite.O (EnrichedCat.of SSet.{0} Target)
  let e := SimplicialPresheaf.nativeYonedaIso (B := B) (op apex : B)
    (SimplicialPresheaf.rep (B := B) (op source : B))
  change movingLeg true ≫ e.inv = movingLeg false ≫ e.inv at h
  have hp := (cancel_mono e.inv).1 h
  have hb := ConcreteCategory.congr_hom (NatTrans.congr_app hp (op ⦋0⦌)) PUnit.unit
  exact Bool.noConfusion (show true = false from hb)

set_option quotPrecheck false in
set_option maxHeartbeats 700000 in
theorem movingLegsGiveDistinctReplacementTransformations :
    (movingCocone true).originalReplacementTransformation
      (𝟙 (StrictEnrichedCocone.originalOppositeRepresentableDiagram diagram)) ≠
    (movingCocone false).originalReplacementTransformation
      (𝟙 (StrictEnrichedCocone.originalOppositeRepresentableDiagram diagram)) := by
  intro h
  apply movingLegsGiveDistinctOriginalPoints
  have h' : (movingCocone true).originalRepresentableTransformation =
      (movingCocone false).originalRepresentableTransformation := by
    simpa only [StrictEnrichedCocone.originalReplacementTransformation, Category.comp_id] using h
  let A := StrictEnrichedCocone.originalRepresentableDiagonal (I := Shape) apex
  let G := StrictEnrichedCocone.originalOppositeRepresentableDiagram diagram
  let point (f : A ⟶ G) :=
    eHomEquiv SSet.{0} (EnrichedFunctorCategory.component (V := SSet.{0})
      (C := Shapeᵒᵖ) (A := StrictEnrichedCocone.Presheaves
        (NativeCoherentOpposite.O (EnrichedCat.of SSet.{0} Target))) f movingIndex)
  exact ((movingCocone true).originalRepresentableTransformation_component movingIndex).symm.trans
    ((congrArg point h').trans ((movingCocone false).originalRepresentableTransformation_component movingIndex))
