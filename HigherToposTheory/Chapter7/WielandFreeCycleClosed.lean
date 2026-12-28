module

public import HigherToposTheory.Chapter7.WielandFreeCycleData

/-!
# Finite cycles as relations among boundary evaluations

A sum of columns vanishes exactly when it vanishes on every normalized
cochain. The cochain equivalence identifies these tests with coboundaries.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.FreeCycle

variable {X : SSet.{0}} {n : ℕ}

/-- A finite sum of simplices is a cycle exactly when its boundary columns sum to zero. -/
theorem closed_iff (s : Finset (X _⦋n + 1⦌)) :
    CycleProduct.Closed s ↔ ∑ i ∈ s, column i = 0 := by
  rw [funext_iff, (ncEquiv X n).surjective.forall]
  simp only [CycleProduct.Closed, boundary_evaluation, column, Finset.sum_apply, coord,
    Pi.zero_apply, ncEquiv_apply, SimplicialObject.δ]

end HigherToposTheory.WielandTower.FreeCycle
