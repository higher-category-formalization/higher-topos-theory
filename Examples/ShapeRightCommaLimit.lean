module

import HigherToposTheory.Chapter4.OrdinaryNerveCones
import HigherToposTheory.Chapter7.ToposShape.ShapeRightCommaLimit

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories (IsFinal)
open HigherToposTheory.ToposShape
open scoped Simplicial

namespace HigherToposTheory.Examples

noncomputable section

private def zeroInitial : Limits.IsInitial (0 : Fin 2) :=
  Limits.IsInitial.ofUniqueHom (fun j ↦ homOfLE (Fin.zero_le j))
    (fun _ _ ↦ Subsingleton.elim _ _)

private abbrev twoStageCone :=
  nerveConeDiagram (coneOfDiagramInitial zeroInitial (𝟭 (Fin 2)))

/-- The cone on the identity diagram of the two-element order recovers its
initial vertex as the final point of the right comma for the identity functor. -/
theorem twoStageCone_finalRightComma :
    let C := nerve (Fin 2)
    let a : C _⦋0⦌ := nerveEquiv.symm (0 : Fin 2)
    let p := simplicialOvercategoryProjection (SSet.const a : (Δ[0] : SSet.{0}) ⟶ C)
    ∃ w : (pullback p (𝟙 C)) _⦋0⦌,
      IsFinal _ w ∧ (pullback.snd p (𝟙 C)).app (op ⦋0⦌) w = a := by
  intro C a p
  let c := twoStageCone
  have hc : IsLimitDiagram c :=
    (isLimitDiagram_nerveConeDiagram_iff _).2
      ⟨limitOfDiagramInitial zeroInitial (𝟭 (Fin 2))⟩
  let pBase := simplicialOvercategoryProjection (simplicialJoinInr Δ[0] C ≫ c)
  let e := ((Over.pullbackId).app (Over.mk pBase)).inv
  have he : categoricalEquivalences e.left := categoricalEquivalences.of_isIso _
  have h := exists_final_rightComma_of_limitConeComparison (𝟙 C) c c hc hc e he
  have hapex : SSet.yonedaEquiv (simplicialJoinInl Δ[0] C ≫ c) = a := by
    change SSet.yonedaEquiv (simplicialJoinInl Δ[0] C ≫ twoStageCone) = _
    rw [nerveConeDiagram_inl]
    change SSet.yonedaEquiv (SSet.yonedaEquiv.symm a) = a
    exact Equiv.apply_symm_apply _ _
  let Q (b : C _⦋0⦌) : Prop :=
    let q := simplicialOvercategoryProjection (SSet.const b : (Δ[0] : SSet.{0}) ⟶ C)
    ∃ w : (pullback q (𝟙 C)) _⦋0⦌,
      IsFinal _ w ∧ (pullback.snd q (𝟙 C)).app (op ⦋0⦌) w = b
  change Q (SSet.yonedaEquiv (simplicialJoinInl Δ[0] C ≫ c)) at h
  exact (congrArg Q hapex).mp h

end

end HigherToposTheory.Examples
