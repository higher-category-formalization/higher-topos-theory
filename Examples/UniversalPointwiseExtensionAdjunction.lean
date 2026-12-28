module

import HigherToposTheory.Chapter4.RelativeFatJoinLeftExtensionCylinder
import HigherToposTheory.Chapter5.UniversalPointwiseExtensionAdjunction
import HigherToposTheory.Chapter5.PresheafSequentialColimits

/-! The target inclusion of the walking edge has different source and
target endpoints. Its actual universal left Kan extension gives the
restriction adjunction through the time-one relative cylinder. -/

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open HigherToposTheory
open LeanFormalizations.Quasicategories
open scoped Simplicial

set_option maxHeartbeats 550000 in
set_option backward.isDefEq.respectTransparency false in
example :
    let A := (Δ[0] : SSet.{1})
    let B := (Δ[1] : SSet.{1})
    let q : A ⟶ B := stdSimplex.δ (0 : Fin 2)
    let D := functorSimplicialSet A spaces.{0}
    let W := functorSimplicialSet D spaces.{0}
    let b : A ⟶ W := curry ((β_ D A).hom ≫ uncurry (𝟙 D))
    ∃ H : LeftExtensionCylinder q ⟶ W,
      let e := RelativeFatJoin.leftExtensionCylinderIso q
      (RelativeFatJoin.inl (Over.mk q) (Over.mk (𝟙 B)) ≫ e.inv ≫ H = b) ∧
      IsQuasicategoryLeftAdjoint
        (curry ((β_ B D).hom ≫
          uncurry (RelativeFatJoin.inr (Over.mk q) (Over.mk (𝟙 B)) ≫ e.inv ≫ H)))
        ((pre q).app spaces.{0}) := by
  intro A B q D W b
  let : FunctorToTypes.Small.{0} A := fun _ ↦
    small_of_injective SSet.stdSimplex.objEquiv.injective
  let : FunctorToTypes.Small.{0} B := fun _ ↦
    small_of_injective SSet.stdSimplex.objEquiv.injective
  let : W.Quasicategory := functorSimplicialSet_quasicategory _ _
  have hW : PresheafAmbient.AdmitsSmallColimits.{0, 1} W := by
    intro I hI g
    exact exists_colimitDiagram_functorSpaces g
  obtain ⟨_, _, hExt⟩ := SmallLeftKanAdjoint.exists_pointwiseLeftKanExtension_leftAdjoint q hW
  obtain ⟨H, hSource, _, hKan⟩ := hExt b
  let e := RelativeFatJoin.leftExtensionCylinderIso q
  have h₀ := RelativeFatJoin.sourceIn_leftExtensionCylinderIso q
  have h₁ := RelativeFatJoin.targetIn_leftExtensionCylinderIso q
  have hLeft : RelativeFatJoin.inl (Over.mk q) (Over.mk (𝟙 B)) ≫ e.inv ≫ H = b := by
    rw [← h₀, Category.assoc, Iso.hom_inv_id_assoc, hSource]
  have hRight : RelativeFatJoin.inr (Over.mk q) (Over.mk (𝟙 B)) ≫ e.inv ≫ H =
      LeftExtensionCylinder.targetIn q ≫ H := by
    rw [← h₁, Category.assoc, Iso.hom_inv_id_assoc]
  refine ⟨H, hLeft, ?_⟩
  rw [hRight]
  exact isQuasicategoryLeftAdjoint_of_universalEvaluation_leftKanExtension q H hSource hKan
