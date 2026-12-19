module

import HigherToposTheory.Chapter4.FilteredDiagramSimplices
import HigherToposTheory.Chapter4.FilteredGeometricColimits
import HigherToposTheory.Chapter4.SingularGroupoidCompletion

open CategoryTheory Limits HigherToposTheory
open scoped Simplicial

namespace FilteredDiagramSimplicesExamples

noncomputable section

private abbrev B := (SimplicialObject.const Type).obj Bool

private def step : B ⟶ B := SSet.const true

private def truncateStage (n : ℕ) : Fin 2 :=
  ⟨min n 1, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩

private def stages : ℕ ⥤ SSet.{0} :=
  (show Monotone truncateStage from fun _ _ h ↦ min_le_min_right _ h).functor ⋙
    ComposableArrows.mk₁ step

-- The indexing category has no terminal object.
example (n : ℕ) : ¬ Nonempty (IsTerminal n) := by
  rintro ⟨h⟩
  exact (Nat.not_succ_le_self n) (leOfHom (h.from (n + 1)))

private def firstVertex (b : Bool) : (Δ[0] : SSet.{0}) ⟶ stages.obj 0 := SSet.const b

-- Two distinct vertices at stage zero become equal after the first transition.
example : firstVertex false ≠ firstVertex true ∧
    firstVertex false ≫ colimit.ι stages 0 = firstVertex true ≫ colimit.ι stages 0 := by
  constructor
  · intro h
    have e := congrArg SSet.yonedaEquiv h
    change SSet.yonedaEquiv (SSet.const false : (Δ[0] : SSet.{0}) ⟶ B) =
      SSet.yonedaEquiv (SSet.const true : (Δ[0] : SSet.{0}) ⟶ B) at e
    rw [SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at e
    exact Bool.false_ne_true e
  · let f : (0 : ℕ) ⟶ 1 := homOfLE (by decide)
    have he : firstVertex false ≫ stages.map f = firstVertex true ≫ stages.map f := by
      change (SSet.const false : (Δ[0] : SSet.{0}) ⟶ B) ≫ (SSet.const true : B ⟶ B) =
        (SSet.const true : (Δ[0] : SSet.{0}) ⟶ B) ≫ (SSet.const true : B ⟶ B)
      rw [SSet.comp_const, SSet.comp_const]
    rw [← colimit.w stages f, ← Category.assoc, he, Category.assoc, colimit.w]

example :
    IsCofinal (diagramSimplicesLastVertex (colimit.cocone stages).ι) :=
  isCofinal_diagramSimplicesLastVertex_of_isColimit (colimit.isColimit stages)

private def intervalCollapse : (Δ[1] : SSet.{0}) ⟶ Δ[0] :=
  SSet.stdSimplex.map (SimplexCategory.isTerminalZero.from ⦋1⦌)

-- The source stages here are intervals, which are not Kan.
example :
    ¬ (Δ[1] : SSet.{0}).KanComplex ∧
      simplicialGeometricWeakEquivalences (colimMap ((Functor.const ℕ).map intervalCollapse)) :=
  ⟨not_kanComplex_stdSimplex_one,
    simplicialGeometricWeakEquivalences_colimMap_of_isFiltered _ fun _ ↦
      simplicialGeometricWeakEquivalences_stdSimplex _⟩

end

end FilteredDiagramSimplicesExamples
