module

public import HigherToposTheory.Chapter7.WielandCycleProductData
import HigherToposTheory.Chapter7.WielandBoundaryEvaluation

/-!
# The first coordinate of the shuffle boundary

Fixing the second simplex turns the shuffle sum into a cochain on the
first factor. Its coboundary vanishes on a closed sum of simplices.
-/

public section

open CategoryTheory SSet Simplicial MonoidalCategory

namespace HigherToposTheory.WielandTower.CycleProduct

open GridPath GridCycle

variable {X Y : SSet.{0}} {p q : ℕ}

/-- A cycle in the first factor kills the first coordinate of the shuffle boundary. -/
theorem first_zero (s : Finset (X _⦋p + 1⦌)) (hs : Closed s)
    (v : Y _⦋q⦌) (c : NC (X ⊗ Y) (p + q)) :
    (∑ u ∈ s, ∑ i : Fin (p + 2), ∑ a : Grid p q,
      c.val (shuffle (p := p) (q := q) (X.δ i u) v a)) = 0 := by
  obtain ⟨d, hd⟩ := GridNormal.first_sum c v
  simpa only [boundary_evaluation, hd, SimplicialObject.δ] using hs d

end HigherToposTheory.WielandTower.CycleProduct
