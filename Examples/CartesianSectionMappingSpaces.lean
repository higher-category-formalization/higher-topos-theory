module

import HigherToposTheory.Chapter5.CartesianSectionMappingSpaces
import HigherToposTheory.Chapter2.CartesianBaseChangePreservation
import HigherToposTheory.Chapter3.MarkedCartesianFibrations

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite SSet
open HigherToposTheory HigherToposTheory.CartesianSectionMappingSpaces
open HigherToposTheory.PointwiseKanExtension
open LeanFormalizations.Quasicategories (sectionSpace HasSimplicialHomotopyInverse)
open scoped Simplicial

noncomputable section

private abbrev I : SSet.{0} := Δ[1]
private abbrev unit : I ⟶ (Δ[0] : SSet.{0}) := stdSimplex.isTerminalObj₀.from I
private abbrev projection : I ⊗ I ⟶ I := snd _ _
private abbrev one : I _⦋0⦌ := stdSimplex.obj₀Equiv.symm 1

private theorem productPullback : IsPullback (fst I I) projection unit unit :=
  IsPullback.of_is_product' (tensorProductIsBinaryProduct I I) stdSimplex.isTerminalObj₀

private theorem projectionCartesian : IsCartesianFibration projection :=
  isCartesianFibration_of_isPullback productPullback (MarkedSSet.isCartesianFibration_toPoint I)

private def diagonal : I ⟶ I ⊗ I := lift (𝟙 I) (𝟙 I)
private def constantFirst : I ⟶ I ⊗ I := lift (SSet.const one) (𝟙 I)
private def terminalPair : (Δ[0] : SSet.{0}) ⟶ I ⊗ I :=
  lift (SSet.const one) (SSet.const one)

private def source : (sectionSpace projection (𝟙 I)) _⦋0⦌ :=
  (strictSectionVertexEquiv projection (𝟙 I)).symm ⟨diagonal, lift_snd _ _⟩

private def target : (sectionSpace projection (𝟙 I)) _⦋0⦌ :=
  (strictSectionVertexEquiv projection (𝟙 I)).symm ⟨constantFirst, lift_snd _ _⟩

private theorem targetCartesian : IsCartesianEdge projection constantFirst := by
  apply isCartesianEdge_of_isPullback productPullback
  rw [constantFirst, lift_fst]
  exact (MarkedSSet.isCartesianFibration_toPoint I).isCartesianEdge_const _

/-- Both terminal values give the literal vertex `(1,1)`, while the source
section traverses the walking arrow in the first coordinate. -/
example :
    (strictSectionVertexEquiv projection (𝟙 I) source).val ≫ fst I I = 𝟙 I ∧
    SSet.const ((terminalEvaluation projection).app (op ⦋0⦌) source) = terminalPair ∧
    SSet.const ((terminalEvaluation projection).app (op ⦋0⦌) target) = terminalPair ∧
    trivialKanFibrations (rightMappingSpaceMap (terminalEvaluation projection) source target) ∧
    HasSimplicialHomotopyInverse
      (rightMappingSpaceMap (terminalEvaluation projection) source target) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [source, Equiv.apply_symm_apply]
    exact lift_fst _ _
  · rw [terminalEvaluation_vertex, source, Equiv.apply_symm_apply]
    change (SSet.const one : Δ[0] ⟶ I) ≫ diagonal = terminalPair
    apply CartesianMonoidalCategory.hom_ext <;>
      simp only [diagonal, terminalPair, Category.assoc, lift_fst, lift_snd, Category.comp_id]
  · rw [terminalEvaluation_vertex, target, Equiv.apply_symm_apply]
    change (SSet.const one : Δ[0] ⟶ I) ≫ constantFirst = terminalPair
    apply CartesianMonoidalCategory.hom_ext <;>
      simp only [constantFirst, terminalPair, Category.assoc, lift_fst, lift_snd,
        Category.comp_id, SSet.comp_const]
  · apply trivialKanFibrations_rightMappingSpaceMap_terminalEvaluation _ projectionCartesian
    simpa only [target, Equiv.apply_symm_apply] using targetCartesian
  · apply hasSimplicialHomotopyInverse_rightMappingSpaceMap_terminalEvaluation _ projectionCartesian
    simpa only [target, Equiv.apply_symm_apply] using targetCartesian
