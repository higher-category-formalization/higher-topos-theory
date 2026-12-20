import HigherToposTheory.Chapter2.StandardSimplexRealization

/-!
The singular comparison evaluates the cofaces of the walking edge at its two distinct vertices.
The realization comparison also recovers the identity of that edge from the actual Kan unit.
-/

open CategoryTheory Opposite HigherToposTheory
open scoped Simplicial

example :
    (standardSimplexSingularIso.hom.app (Δ[1] : SSet)).app (op ⦋0⦌)
      (ULift.up (SSet.stdSimplex.δ (1 : Fin 2))) = SSet.stdSimplex.obj₀Equiv.symm 0 ∧
    (standardSimplexSingularIso.hom.app (Δ[1] : SSet)).app (op ⦋0⦌)
      (ULift.up (SSet.stdSimplex.δ (0 : Fin 2))) = SSet.stdSimplex.obj₀Equiv.symm 1 := by
  constructor
  · simp only [standardSimplexSingularIso_hom_app_app, SSet.stdSimplex.δ_one_eq_const,
      SSet.yonedaEquiv_const]
  · simp only [standardSimplexSingularIso_hom_app_app, SSet.stdSimplex.δ_zero_eq_const,
      SSet.yonedaEquiv_const]

example :
    (SSet.stdSimplex.leftKanExtensionUnit SSet.stdSimplex).app ⦋1⦌ ≫
      standardSimplexRealizationIso.hom.app (Δ[1] : SSet) = 𝟙 (Δ[1] : SSet) := by
  exact standardSimplexRealizationIso_unit ⦋1⦌
