module

import HigherToposTheory.Chapter1.ProjectiveDiagramModel
import Mathlib.CategoryTheory.ComposableArrows.Basic
import Mathlib.Tactic.FinCases

/-! The diagram with identity transition on the horn maps to the diagram with
the horn inclusion as transition. The component at 0 is the identity,
and the component at 1 is the horn inclusion. -/

open CategoryTheory ComposableArrows HomotopicalAlgebra HigherToposTheory SSet
open scoped Simplicial SSet.modelCategoryQuillen

namespace HigherToposTheoryExamples

private abbrev hornInclusion := (horn.{0} 1 (0 : Fin 2)).ι

private abbrev hornDiagram : Fin 2 ⥤ SSet.{0} := mk₁ (𝟙 (Λ[1, 0] : SSet.{0}))

private abbrev simplexDiagram : Fin 2 ⥤ SSet.{0} := mk₁ hornInclusion

private def hornComparison : hornDiagram ⟶ simplexDiagram :=
  homMk₁ (𝟙 _) hornInclusion (by change 𝟙 _ ≫ _ = 𝟙 _ ≫ _; rfl)

private theorem hornInclusion_no_self_lift :
    ¬ HasLiftingProperty hornInclusion hornInclusion := by
  intro h
  let sq : CommSq (𝟙 _) hornInclusion hornInclusion (𝟙 _) := ⟨by simp⟩
  let e : (Δ[1] : SSet.{0}) _⦋1⦌ := stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)
  let x := sq.lift.app (Opposite.op ⦋1⦌) e
  have hx := congrArg (fun f ↦ f.app (Opposite.op ⦋1⦌) e) sq.fac_right
  change x.val = e at hx
  have he : e ∈ (horn 1 (0 : Fin 2)).obj (Opposite.op ⦋1⦌) := hx ▸ x.property
  exact objEquiv_symm_notMem_horn_of_isIso 0 (𝟙 ⦋1⦌) he

example :
    letI := projectiveKanQuillenModelCategory (Fin 2)
    WeakEquivalence hornComparison ∧ ¬ Fibration hornComparison := by
  let := projectiveKanQuillenModelCategory (Fin 2)
  constructor
  · rw [weakEquivalence_iff, projectiveKanQuillenModelCategory_geometricWeakEquivalences]
    intro j
    fin_cases j
    · change simplicialGeometricWeakEquivalences (𝟙 (Λ[1, 0] : SSet.{0}))
      rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
      exact (MorphismProperty.inverseImage _ _).id_mem _
    · change simplicialGeometricWeakEquivalences hornInclusion
      exact ((anodyneExtensions_iff_mono_and_simplicialGeometricWeakEquivalences _).1
        (anodyneExtensions.horn_ι 0)).2
  · intro hp
    have hp' := (fibration_iff _).1 hp
    rw [projectiveKanQuillenModelCategory_fibrations_eq_hornRlp] at hp'
    exact hornInclusion_no_self_lift
      (hp' (1 : Fin 2) _ (modelCategoryQuillen.horn_ι_mem_J 1 0))

end HigherToposTheoryExamples
