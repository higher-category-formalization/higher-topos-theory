module

import HigherToposTheory.Chapter5.CompactSpacesIntegralHomology
import HigherToposTheory.Chapter5.FiniteKanComplexLoops

/-!
# Integral homology of the Kan replacement of the circle

The compact-space bound applies even though the original Kan complex is infinite.
-/

open CategoryTheory Limits

universe u

namespace HigherToposTheory

example :
    let R : AddCommGrpCat.{u} := AddCommGrpCat.of (ULift.{u} ℤ)
    ¬ circleKan.{u}.obj.Finite ∧
      ∃ d : ℕ, (∀ n, Module.Finite ℤ (circleKan.{u}.obj.homology (C := AddCommGrpCat.{u}) R n)) ∧
        ∀ n, d ≤ n → IsZero (circleKan.{u}.obj.homology R n) := by
  refine ⟨fun h ↦ ?_, exists_finite_bound_integralSimplicialHomology_of_isCompactObject_spaces
    circleKan isCompactObject_circleKan⟩
  have := circleKan.{u}.property
  exact (isEmpty_retract_circleKan_of_finite_kanComplex circleKan.obj).false (Retract.refl _)

end HigherToposTheory
