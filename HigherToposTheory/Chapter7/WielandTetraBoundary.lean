module

public import HigherToposTheory.Chapter7.WielandTetraBits
import HigherToposTheory.Chapter7.WielandCocycle

/-!
# The tetrahedral boundary relation

For the degree-three test in HTT Warning 7.2.2.31, the normalized cocycle
of a simplicial map sums to zero on the five faces of every four-simplex.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower

/-- The five tetrahedral evaluations sum to zero in characteristic two. -/
theorem tetra_boundary (f : EM 2 ⟶ EM 3) (y : (EM 2) _⦋4⦌) :
    emEval f (tetraFace y 0) + emEval f (tetraFace y 1) + emEval f (tetraFace y 2) +
      emEval f (tetraFace y 3) + emEval f (tetraFace y 4) = 0 := by
  have h := (cycleEquiv (EM 2) 3 f).property y
  rw [ncDelta_apply, Fin.sum_univ_five] at h
  exact h

end HigherToposTheory.WielandTower
