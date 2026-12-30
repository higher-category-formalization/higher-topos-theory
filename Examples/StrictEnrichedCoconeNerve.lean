module

import HigherToposTheory.Chapter4.StrictEnrichedCoconeHomPresheaf
import HigherToposTheory.Chapter4.StrictEnrichedConeNerve
import HigherToposTheory.Chapter3.EnrichedModel.EnrichedGenerators

/-!
The strict one-object diagram and the apex are fixed while a leg varies in a
two-point enriched Hom. The two actual coherent-nerve cocones differ.
-/

open CategoryTheory EnrichedCategory EnrichedOrdinaryCategory MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (toUnit)
open HigherToposTheory
open HigherToposTheory.EnrichedModel
open LeanFormalizations.Quasicategories.EnrichedOver (constant)
open scoped Simplicial

noncomputable section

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

example : (movingCocone true).nerve ≠ (movingCocone false).nerve := by
  intro h
  let x : Shape := (PUnit.unit : PUnit)
  have hp := (StrictEnrichedCocone.leg_heq_of_nerve_eq h x).eq
  change movingLeg true = movingLeg false at hp
  have he := ConcreteCategory.congr_hom (NatTrans.congr_app hp (op ⦋0⦌)) PUnit.unit
  exact Bool.noConfusion (show true = false from he)

private abbrev identityReplacement := SimplicialPresheaf.Transformation.identity
  (StrictEnrichedCocone.homConeTarget (F := diagram) apex)

example : (movingCocone true).homLimitComparison apex identityReplacement ≠
    (movingCocone false).homLimitComparison apex identityReplacement := by
  intro h
  let x : Shape := (PUnit.unit : PUnit)
  have he := congrArg (fun f ↦ f ≫ SimplicialPresheaf.strictLimitProjection x) h
  have ht := (movingCocone true).homLimitComparison_projection apex identityReplacement x
  have hf := (movingCocone false).homLimitComparison_projection apex identityReplacement x
  have hm := ht.symm.trans (he.trans hf)
  have hi : identityReplacement.mapValue x = 𝟙 _ :=
    SimplicialPresheaf.Transformation.mapValue_identity
      (B := EnrichedCat.of SSet.{0} Shape) (StrictEnrichedCocone.homConeTarget (F := diagram) apex) x
  rw [hi] at hm
  let leg (b : Bool) : (apex ⟶[SSet.{0}] apex) ⟶ TwoPoints :=
    eHomWhiskerRight SSet.{0} ((eHomEquiv SSet.{0}).symm (movingLeg b)) apex
  change leg true ≫ 𝟙 TwoPoints = leg false ≫ 𝟙 TwoPoints at hm
  simp only [Category.comp_id] at hm
  have hp := ConcreteCategory.congr_hom (NatTrans.congr_app hm (op ⦋0⦌)) PUnit.unit
  dsimp only [leg] at hp
  rw [eHomWhiskerRight, eHomWhiskerRight, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hp
  exact Bool.noConfusion (show true = false from hp)

private abbrev oppositeDiagram : EnrichedFunctor SSet.{0} Shapeᵒᵖ Targetᵒᵖ :=
  StrictEnrichedCone.oppositeDiagram diagram

set_option backward.isDefEq.respectTransparency false in
private def movingLeftCone (b : Bool) : StrictEnrichedCone oppositeDiagram where
  pt := op apex
  leg _ := movingLeg b
  compatibility x y := by
    change (movingLeg b ⊗ₘ diagram.map y.unop x.unop) ≫
      eComp SSet.{0} (op apex) (op source) (op source) = toUnit _ ≫ movingLeg b
    have he := tensorHom_eComp_op_eq SSet.{0} (C := Target) (x := op source)
      (y := op source) (z := op apex) (movingLeg b) (diagram.map y.unop x.unop)
    refine he.trans ?_
    have h := (movingCocone b).compatibility y.unop x.unop
    change (diagram.map y.unop x.unop ⊗ₘ movingLeg b) ≫
      eComp SSet.{0} source source apex = toUnit _ ≫ movingLeg b at h
    rw [h, CartesianMonoidalCategory.comp_toUnit_assoc]

example : (movingLeftCone true).nerve ≠ (movingLeftCone false).nerve := by
  intro h
  let x : Shape := (PUnit.unit : PUnit)
  have hp := (StrictEnrichedCone.leg_heq_of_nerve_eq h (op x)).eq
  change movingLeg true = movingLeg false at hp
  have he := ConcreteCategory.congr_hom (NatTrans.congr_app hp (op ⦋0⦌)) PUnit.unit
  exact Bool.noConfusion (show true = false from he)
