module

public import HigherToposTheory.Chapter7.WielandGridCycleData
public import HigherToposTheory.Chapter7.WielandBoundaryEvaluation
import HigherToposTheory.Chapter7.WielandNormalizedEvaluate

/-!
# Spherical simplices annihilate coboundaries

For the Wieland test in HTT Warning 7.2.2.31, spherical simplices give
cycles in every positive degree. The two endpoints of a loop cancel
modulo two. In higher degrees each face is degenerate.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.GridTest

open SimplicialEilenbergMacLane GridCycle

variable {X : SSet.{0}} {x : X _⦋0⦌} {n : ℕ}

/-- Evaluation on a spherical simplex vanishes on every coboundary. -/
theorem kills {s : X _⦋n + 1⦌} (hs : Sphere x s) (c : X ⟶ cochains (ZMod 2) n) :
    emEval (c ≫ coboundaryToCocycles (ZMod 2) n) s = 0 := by
  have face (i : Fin (n + 2)) := hs n (SimplexCategory.δ i) (by
    intro h
    obtain ⟨j, hj⟩ := h i
    exact Fin.succAbove_ne i j hj)
  rw [boundary_evaluation]
  cases n with
  | zero =>
    rw [Fin.sum_univ_two, face 0, face 1]
    exact CharTwo.add_self_eq_zero _
  | succ n =>
    apply Finset.sum_eq_zero
    intro i _
    apply normalized_evaluate c _ (SimplexCategory.const ⦋n + 1⦌ ⦋n + 1⦌ 0)
    · intro h
      exact zero_ne_one (h (a₁ := 0) (a₂ := 1) rfl)
    · rw [face i, ← NatTrans.naturality_apply]
      rfl

end HigherToposTheory.WielandTower.GridTest
