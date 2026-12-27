module

import HigherToposTheory.Chapter7.CoherentCovariantClassifierCoefficients
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import all Examples.CompactArrowPointComma

/-! The empty-to-point presheaf, with distinct values along its base edge, is lifted
in every degree to the full subcategory on its own coefficient vertex. -/

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open HigherToposTheory
open HigherToposTheory.Examples.CompactArrowPointComma (baseChange)
open LeanFormalizations.Quasicategories
open scoped Simplicial

example :
    let C := (Δ[1] : SSet.{1})
    let D := (AsSmall.{1} SimplexCategory)ᵒᵖ
    let P := functorSimplicialSet C spaces.{0}
    let v := (functorSimplicialSetVertexEquiv C spaces.{0}).symm baseChange
    let E := HigherToposTheory.fullSubcategory P (· = HomotopyCategory.mk v)
    let p := pullback.snd pointedSpacesProjection baseChange
    ∃ (c : C ⊗ nerve D ⟶ spaces.{0}) (I : nerve D ⟶ (E : SSet.{1})),
      AreHomotopic (I ≫ E.ι) (curry c) ∧
        ∀ d : D, LeftFibrationCovariantZigzag (Over.mk p)
          (Over.mk (pullback.snd pointedSpacesProjection (lift (𝟙 C) (SSet.const (nerveVertex d)) ≫ c))) := by
  intro C D P v E p
  let : P.Quasicategory := functorSimplicialSet_quasicategory _ _
  let : (E : SSet.{1}).Quasicategory := fullSubcategory_quasicategory _
  let F : D ⥤ Over C := (Functor.const D).obj (Over.mk p)
  let x : (E : SSet.{1}) _⦋0⦌ := ⟨v, (mem_fullSubcategory_obj_zero _ _).2 rfl⟩
  have hp : leftFibrations p :=
    leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _) leftFibrations_pointedSpacesProjection
  apply exists_coherentCoefficientDiagram_of_degreeClassifiers F (fun _ ↦ hp)
    E.ι (isFullyFaithful_fullSubcategory_ι _) (fun _ ↦ x)
  intro d
  change LeftFibrationCovariantZigzag (Over.mk p)
    (Over.mk (pullback.snd pointedSpacesProjection
      (functorSimplicialSetVertexEquiv C spaces.{0} v)))
  rw [Equiv.apply_symm_apply]
  exact Relation.EqvGen.refl _
