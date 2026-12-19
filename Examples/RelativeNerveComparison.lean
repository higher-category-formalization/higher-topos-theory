module

import HigherToposTheory.Chapter4.RelativeNerveComparison
import HigherToposTheory.Chapter4.SingularGroupoidCompletion

open CategoryTheory Limits HigherToposTheory LeanFormalizations.Quasicategories
open scoped Simplicial

namespace RelativeNerveComparisonExamples

noncomputable section

private def step : (Δ[1] : SSet.{0}) ⟶ Δ[0] :=
  SSet.stdSimplex.map (SimplexCategory.isTerminalZero.from ⦋1⦌)

private def truncateStage (n : ℕ) : Fin 2 :=
  ⟨min n 1, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩

private def stages : ℕ ⥤ SSet.{0} :=
  (show Monotone truncateStage from fun _ _ h ↦ min_le_min_right _ h).functor ⋙
    ComposableArrows.mk₁ step

-- The initial stage of this nonconstant filtered diagram is not Kan.
example : ¬ (stages.obj 0).KanComplex ∧
    simplicialGeometricWeakEquivalences (relativeNerveCoconeMap (colimit.cocone stages).ι) := by
  refine ⟨not_kanComplex_stdSimplex_one, ?_⟩
  exact simplicialGeometricWeakEquivalences_relativeNerveCoconeMap_of_isColimit (colimit.isColimit stages)

end

end RelativeNerveComparisonExamples
