module

public import HigherToposTheory.Chapter7.WielandEMEvaluation
import HigherToposTheory.Chapter7.WielandCochainDelta

/-!
# Evaluating coboundaries for the Wieland mixed test

The normalized cochain equivalence identifies evaluation on each face by naturality.
Over `ZMod 2`, the resulting face sum has no alternating signs.
-/

@[expose] public noncomputable section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane

/-- A coboundary evaluates on a simplex as the sum of the cochain on its faces. -/
theorem boundary_evaluation {X : SSet.{0}} {m : ℕ}
    (c : X ⟶ cochains (ZMod 2) m) (y : X _⦋m + 1⦌) :
    emEval (c ≫ coboundaryToCocycles (ZMod 2) m) y =
      ∑ j : Fin (m + 2), (c.app _ (X.map (SimplexCategory.δ j).op y)).1 (𝟙 _) := by
  have h := ncDelta_apply (ncEquiv X m c) y
  rw [ncDelta, Equiv.symm_apply_apply] at h
  exact h

end HigherToposTheory.WielandTower
