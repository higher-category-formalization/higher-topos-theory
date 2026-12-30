module

import HigherToposTheory.Chapter5.CompactGeneratorSlices
import HigherToposTheory.Chapter4.CofinalKanComplex

/-!
The source of the nonidentity arrow of the walking arrow lies in the
restricted slice over its target. The lift of its constant colimit cone
has exactly the prescribed restriction and ambient projection.
-/

open CategoryTheory Limits Opposite SSet
open HigherToposTheory HigherToposTheory.FunctorAccessibility
open scoped CategoryTheory.Prod Simplicial

universe u

namespace CompactGeneratorSlicesExamples

noncomputable section

private abbrev I := (Δ[1] : SSet.{u})
private abbrev P := (Δ[0] : SSet.{u})
private abbrev left := stdSimplex.obj₀Equiv.symm (0 : Fin 2)
private abbrev right := stdSimplex.obj₀Equiv.symm (1 : Fin 2)
private abbrev lastVertex : P.{u} ⟶ I := SSet.const right

private abbrev sourceObjects : ObjectProperty I.{u}.HomotopyCategory :=
  fun q ↦ SSet.HomotopyCategory.objEquiv q = left

private abbrev inclusion := (fullSubcategory I.{u} sourceObjects).ι

private def generatorPoint : P.{u} ⟶ (fullSubcategory I sourceObjects : SSet.{u}) :=
  SSet.const ⟨left, (mem_fullSubcategory_obj_zero sourceObjects _).2 rfl⟩

private abbrev walkingArrow : simplicialRightCone P.{u} ⟶ I :=
  (simplicialJoinStdIso 0 0).hom

private theorem walkingArrow_base :
    simplicialRightConeDiagram.app P.{u} ≫ walkingArrow = generatorPoint ≫ inclusion := by
  change simplicialJoinInl P P ≫ walkingArrow = generatorPoint ≫ inclusion
  rw [simplicialJoinStdIso_inl]
  have hl : AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌ = SimplexCategory.δ (1 : Fin 2) := by
    ext i
    fin_cases i
    rfl
  rw [hl]
  exact stdSimplex.δ_one_eq_const.{u}

private theorem walkingArrow_tip :
    simplicialRightConePoint.app P.{u} ≫ walkingArrow = lastVertex := by
  change simplicialJoinInr P P ≫ walkingArrow = lastVertex
  rw [simplicialJoinStdIso_inr]
  have hr : AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌ = SimplexCategory.δ (0 : Fin 2) := by
    ext i
    fin_cases i
    rfl
  rw [hr]
  exact stdSimplex.δ_zero_eq_const.{u}

private def slicePoint : P.{u} ⟶ joinComma inclusion lastVertex :=
  joinCommaOfCone inclusion lastVertex generatorPoint walkingArrow walkingArrow_base walkingArrow_tip

private abbrev ambientCone : simplicialRightCone P.{u} ⟶ I := SSet.const left

/-- A colimit over the nonidentity arrow lifts to the full slice on its
source. The conclusion fixes the entire map to the ambient category. -/
theorem lifts_original_colimit :
    ∃ b : simplicialRightCone P.{u} ⟶ joinComma inclusion lastVertex,
      simplicialRightConeDiagram.app P ≫ b = slicePoint ∧
        b ≫ pullback.fst _ _ ≫ simplicialOvercategoryProjection lastVertex = ambientCone ∧
        IsColimitDiagram b := by
  apply exists_joinCommaColimit_over sourceObjects lastVertex slicePoint ambientCone
  · rw [pullback.condition]
    have h : slicePoint.{u} ≫ pullback.snd _ _ = generatorPoint.{u} :=
      joinCommaOfCone_source _ _ _ _ _ _
    rw [← Category.assoc, h]
    change simplicialRightConeDiagram.app P.{u} ≫ SSet.const left = _
    rw [SSet.comp_const]
    rfl
  · exact isColimitDiagram_const_of_isWeaklyContractible (isWeaklyContractible_stdSimplex ⦋0⦌) left
  · change (SSet.const (X := simplicialRightCone P) left).app (op ⦋0⦌)
      (simplicialRightConeVertex P) = left
    simp [SSet.const_app, SimplexCategory.const_eq_id]

end

end CompactGeneratorSlicesExamples
