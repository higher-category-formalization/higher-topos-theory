module

import HigherToposTheory.Chapter7.CoherentCovariantDiagramClassifierSmall
import all Examples.CompactArrowPointComma

/-! The literal empty-to-point pointed presheaf keeps its original small classifier
in every degree of a single coherent diagram. -/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite SSet
open HigherToposTheory
open HigherToposTheory.Examples.CompactArrowPointComma (baseChange)
open LeanFormalizations.Quasicategories
open scoped Simplicial

example :
    let C := (Δ[1] : SSet.{1})
    let D := (AsSmall.{1} SimplexCategory)ᵒᵖ
    let p := pullback.snd pointedSpacesProjection baseChange
    ∃ c : C ⊗ nerve D ⟶ spaces.{0}, ∀ d : D,
      let q := lift (𝟙 C) (SSet.const (nerveEquiv.symm d)) ≫ c
      AreHomotopic q baseChange ∧ LeftFibrationCovariantZigzag (Over.mk p)
        (Over.mk (pullback.snd pointedSpacesProjection q)) := by
  intro C D p
  let F : D ⥤ Over C := (Functor.const D).obj (Over.mk p)
  have hp : leftFibrations p :=
    leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _) leftFibrations_pointedSpacesProjection
  exact exists_smallCoherentCovariantDiagramClassifier F (fun _ ↦ hp) (fun _ ↦ baseChange)
    (fun _ ↦ Relation.EqvGen.refl _)
