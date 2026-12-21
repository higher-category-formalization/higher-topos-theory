module

import HigherToposTheory.Chapter3.MaximalMarkingQuillenEquivalence
import HigherToposTheory.Chapter4.CofinalContravariantEquivalence
import HigherToposTheory.Chapter4.SingularGroupoidCompletion

/-! The two marked endpoint inclusions over the interval and the original maximal-marking unit. -/

open CategoryTheory HigherToposTheory HigherToposTheory.MarkedSSet SSet
open scoped Simplicial

universe u

namespace MaximalMarkingQuillenEquivalenceExamples

private abbrev interval := (Δ[1] : SSet.{u})

private def endpoint (k : Fin 2) : Over.mk (stdSimplex.δ k) ⟶ Over.mk (𝟙 interval.{u}) :=
  Over.homMk (stdSimplex.δ k) (Category.comp_id _)

-- Restriction to the terminal endpoint passes the test. The other endpoint fails it.
example : ¬ interval.{u}.KanComplex ∧
    maximalMarkingEquivalences interval.{u} ((flatOver interval.{u}).map (endpoint.{u} 0)) ∧
    ¬ maximalMarkingEquivalences interval.{u} ((flatOver interval.{u}).map (endpoint.{u} 1)) := by
  refine ⟨not_kanComplex_stdSimplex_one, ?_, ?_⟩
  · rw [maximalMarkingEquivalences_iff_contravariant]
    have h := (isCofinal_iff_contravariantHEquivalence_over_target
      (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ interval.{u})).1 isCofinal_terminalEndpoint
    exact h
  · rw [maximalMarkingEquivalences_iff_contravariant]
    intro h
    exact not_isCofinal_initialEndpoint
      ((isCofinal_iff_contravariantHEquivalence_over_target
        (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ interval.{u})).2 h)

-- Maximal marking changes the marking of the identity diagram over the interval.
-- Its original unit is nevertheless a weak equivalence in the localized model.
example :
    let X := (flatOver interval.{u}).obj (Over.mk (𝟙 interval.{u}))
    maximalMarkingEquivalences interval.{u} ((sharpOverAdjunction interval.{u}).unit.app X) ∧
      ¬ IsIso ((sharpOverAdjunction interval.{u}).unit.app X) := by
  intro X
  refine ⟨maximalMarkingEquivalences_sharpOverAdjunction_unit X, ?_⟩
  rw [isIso_sharpOverAdjunction_unit_app_iff]
  intro h
  obtain ⟨v, hv⟩ := (mem_flat_marked_iff interval.{u} (𝟙 _)).1 (h (𝟙 _))
  have same (k : Fin 2) : stdSimplex.δ k = SSet.const (X := (Δ[0] : SSet.{u})) v := by
    rw [← Category.comp_id (stdSimplex.δ k), ← hv, SSet.comp_const]
  exact Fin.zero_ne_one (SimplexCategory.δ_injective
    (SSet.stdSimplex.map_injective ((same 0).trans (same 1).symm)))

end MaximalMarkingQuillenEquivalenceExamples
