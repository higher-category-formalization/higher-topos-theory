module

public import HigherToposTheory.Chapter7.WielandSquareProbeFlip
import Mathlib.Tactic.FinCases

/-!
# Fixed faces of the six (2,2)-shuffles

For the product test in HTT Warning 7.2.2.31, deleting an endpoint or a
vertex between two steps in the same direction skips a value in that
coordinate. These are precisely the faces left unpaired by the flip.
-/

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.SquareProbe

/-- At a fixed face, at least one projection misses a vertex of the 2-simplex. -/
public theorem missing (i : Fin 6 × Fin 5) (h : flip i = i) :
    ¬ Function.Surjective (SimplexCategory.δ i.2 ≫ L i.1).toOrderHom ∨
    ¬ Function.Surjective (SimplexCategory.δ i.2 ≫ R i.1).toOrderHom := by
  obtain ⟨s, j⟩ := i
  revert h
  fin_cases s <;> fin_cases j <;> decide

end HigherToposTheory.WielandTower.SquareProbe
