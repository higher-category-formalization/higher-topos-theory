module

public import HigherToposTheory.Chapter7.WielandFreeCycleNormal

/-!
# Realizing a functional on boundary columns

For the finite-cycle detection argument in HTT Warning 7.2.2.31, the
functional obtained by linear extension gives a primitive by evaluation
on simplex coordinates. The face sum is finite even for an infinite simplicial set.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.FreeCycle

open SimplicialEilenbergMacLane

variable {X : SSet.{0}} {n : ℕ}

/-- A linear functional on boundary columns evaluates as a coboundary. -/
theorem realize (L : (NC X n → ZMod 2) →ₗ[ZMod 2] ZMod 2) :
    ∃ c : X ⟶ cochains (ZMod 2) n, ∀ u : X _⦋n + 1⦌,
      emEval (c ≫ coboundaryToCocycles _ _) u = L (column u) := by
  obtain ⟨d, hd⟩ := normalized L
  refine ⟨(ncEquiv X n).symm d, fun u => ?_⟩
  rw [boundary_evaluation, column, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← ncEquiv_apply, Equiv.apply_symm_apply]
  exact hd (X.δ i u)

end HigherToposTheory.WielandTower.FreeCycle
