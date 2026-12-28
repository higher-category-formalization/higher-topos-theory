module

import all HigherToposTheory.Chapter7.ClassicalEtaleOriginalEvaluationCylinder
import all HigherToposTheory.Chapter7.ClassicalEtaleLiftedConeHomotopy
public import HigherToposTheory.Chapter5.IndAmbientCones
import all HigherToposTheory.Chapter5.IndAmbientCones
public import HigherToposTheory.Chapter5.YonedaValueUniverse

/-! The evaluated coefficient cylinder in the universe of the displayed cones. -/

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace HigherToposTheory.HoyoisTestSpaceNaturality

open HypercoverInitiality HoyoisEquivalenceRecognition SliceClassification

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- Lift the literal cone homotopy along the join comparison and the space universe lift. -/
public def liftedIndConeHomotopy {T : SSet.{u+1}}
    {q r : simplicialRightCone T ⟶ spaces.{u}} (H : SSet.Homotopy q r) :
    SSet.Homotopy (IndAmbient.liftCone.{u+1,u+2} q ≫ spacesValueUniverseLift.{u})
      (IndAmbient.liftCone.{u+1,u+2} r ≫ spacesValueUniverseLift.{u}) :=
  let e := uliftJoinStdIso.{u+1,u+2} T ⦋0⦌
  let K := homotopyPrecomp e.inv (liftMappingHomotopy H)
  simplicialHomotopyOfCylinder K.h (K.h₀.trans (Category.assoc _ _ _).symm)
    (K.h₁.trans (Category.assoc _ _ _).symm)

private theorem liftedIndConeHomotopy_base_h {T : SSet.{u+1}}
    {q r : simplicialRightCone T ⟶ spaces.{u}} (H : SSet.Homotopy q r) :
    (homotopyPrecomp (simplicialRightConeDiagram.app _) (liftedIndConeHomotopy H)).h =
      (liftMappingHomotopy (homotopyPrecomp (simplicialRightConeDiagram.app T) H)).h := by
  have h : simplicialRightConeDiagram.app (UL.obj T) ≫ (uliftJoinStdIso.{u+1,u+2} T ⦋0⦌).inv =
      UL.map (simplicialRightConeDiagram.app T) := by
    have h' : UL.map (simplicialRightConeDiagram.app T) ≫
        (uliftJoinStdIso.{u+1,u+2} T ⦋0⦌).hom = simplicialRightConeDiagram.app (UL.obj T) :=
      uliftJoinStdIso_inl T ⦋0⦌
    rw [← h', Category.assoc, Iso.hom_inv_id, Category.comp_id]
  change (simplicialRightConeDiagram.app (UL.obj T) ▷ _) ≫
      ((uliftJoinStdIso.{u+1,u+2} T ⦋0⦌).inv ▷ _) ≫ (liftMappingHomotopy H).h = _
  rw [← Category.assoc, ← comp_whiskerRight, h]
  exact liftMappingHomotopy_pre_h _ _

variable {C : Type u} [SmallCategory C] (J : GrothendieckTopology C) (X : C)

private theorem liftedOriginalEvaluationHomotopy_base_class {Y Z : KanCat.{u}} (f : Y ⟶ Z) :
    let H : SSet.Homotopy (colimitConeDiagram (liftedOriginalEvaluationCone J X Y))
        (colimitConeDiagram (liftedOriginalEvaluationCone J X Z)) :=
      homotopyPrecomp (simplicialRightConeDiagram.app
        ((𝟭 SSet).obj (UL.obj (BoundedMappingIndex J X))))
        (liftedIndConeHomotopy (originalEvaluationHomotopy J X f))
    natTransHom H = chartedEvaluatedCoefficient J (X := X) f := by
  dsimp only
  have hh := liftedIndConeHomotopy_base_h (originalEvaluationHomotopy J X f)
  change _ = (liftedCylinderIso (BoundedMappingIndex J X)).inv ≫
    UL.map (homotopyPrecomp (simplicialRightConeDiagram.app _) (originalEvaluationHomotopy J X f)).h ≫
      spacesValueUniverseLift.{u} at hh
  rw [originalEvaluationHomotopy_base_h] at hh
  unfold chartedEvaluatedCoefficient evaluatedBaseHom
  have h := natTransHom_transport (evaluated_slice_lift J (X := X) Y)
    (evaluated_slice_lift J (X := X) Z) (liftMappingHomotopy (evaluatedPath J (X := X) f))
    (homotopyPrecomp (simplicialRightConeDiagram.app
      ((𝟭 SSet).obj (UL.obj (BoundedMappingIndex J X))))
      (liftedIndConeHomotopy (originalEvaluationHomotopy J X f))) hh.symm
  have h' := congrArg (fun a ↦ eqToHom (congrArg functorHomotopyObj
    (evaluated_slice_lift J (X := X) Y).symm) ≫ a) h
  simpa only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp] using h'.symm

end

end HigherToposTheory.HoyoisTestSpaceNaturality
