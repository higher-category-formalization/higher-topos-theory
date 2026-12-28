module

public import HigherToposTheory.Chapter7.WielandProfileExt
import HigherToposTheory.Chapter7.WielandCocycle

/-!
# Boundary relations for face profiles

In the matrix test for HTT Warning 7.2.2.31, evaluating the profiles of
all facets computes the mod-two coboundary of the operation's cocycle.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower

/-- The evaluations on the facet profiles of every `(n + 2)`-simplex sum to zero. -/
theorem profile_boundary {n : ℕ} (f : EM n ⟶ EM (n + 1)) (y : (EM n) _⦋n + 2⦌) :
    ∑ i : Fin (n + 3), profileEval f (faceProfile ((EM n).map (SimplexCategory.δ i).op y)) = 0 := by
  have h := (cycleEquiv (EM n) (n + 1) f).property y
  rw [ncDelta_apply] at h
  simp only [profileEval_apply]
  exact h

/-- Evaluation on face profiles determines the simplicial operation. -/
theorem profileEval_injective (n : ℕ) : Function.Injective (profileEval (n := n)) := by
  intro f g h
  apply emEval_ext
  intro x
  rw [← profileEval_apply f x, ← profileEval_apply g x, h]

end HigherToposTheory.WielandTower
