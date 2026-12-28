module

public import HigherToposTheory.Chapter7.WielandCycleProductData
import HigherToposTheory.Chapter7.WielandBoundaryEvaluation

/-!
# The second boundary term of a product of cycles

Fixing the first simplex makes the shuffle sum a normalized cochain on
the second factor. Its coboundary evaluates to zero on the second cycle.
-/

public section

open CategoryTheory SSet Simplicial MonoidalCategory

namespace HigherToposTheory.WielandTower.CycleProduct

open GridPath GridCycle

variable {X Y : SSet.{0}} {p q : ℕ}

/-- The faces in the second factor contribute zero to the shuffle boundary. -/
theorem second_zero (t : Finset (Y _⦋q + 1⦌)) (ht : Closed t)
    (u : X _⦋p⦌) (c : NC (X ⊗ Y) (p + q)) :
    (∑ v ∈ t, ∑ i : Fin (q + 2), ∑ a : Grid p q,
      c.val (shuffle (p := p) (q := q) u (Y.δ i v) a)) = 0 := by
  obtain ⟨d, hd⟩ := GridNormal.second_sum c u
  simpa only [boundary_evaluation, hd, SimplicialObject.δ] using ht d

end HigherToposTheory.WielandTower.CycleProduct
