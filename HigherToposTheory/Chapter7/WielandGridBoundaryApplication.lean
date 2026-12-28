module

public import HigherToposTheory.Chapter7.WielandGridBoundaryLeft
public import HigherToposTheory.Chapter7.WielandGridBoundaryPair
public import HigherToposTheory.Chapter7.WielandGridBoundaryWeight
import Mathlib.Data.Fintype.BigOperators

/-!
# The mod-two shuffle boundary formula

For two simplices, sum a function over all the faces of their shuffles.
After the paired interior terms cancel, the right boundary terms reindex
as shuffles of right faces. Transposition gives the left boundary terms.
No assumption on the faces of the two simplices is needed.
-/

public section

open CategoryTheory Simplicial SSet MonoidalCategory

namespace HigherToposTheory.WielandTower.GridBoundary

open GridPath GridCycle GridPartition

variable {X Y : SSet.{0}} {p q : ℕ}

/-- Evaluation on the boundary of a shuffle sum splits over the two input boundaries. -/
theorem formula (w : Weight X Y) (u : X _⦋p + 1⦌) (v : Y _⦋q + 1⦌) :
    (∑ a : Grid (p + 1) (q + 1), ∑ i : Fin (p + 1 + q + 2),
      w (p + 1 + q) ((X ⊗ Y).δ i (shuffle (p := p+1) (q := q+1) u v a))) =
    (∑ k : Fin (p + 2), ∑ b : Grid p (q + 1),
      read (p := p) (q := q+1) w (X.δ k u) v b) +
    ∑ k : Fin (q + 2), ∑ b : Grid (p + 1) q,
      read (p := p+1) (q := q) w u (Y.δ k v) b := by
  classical
  have h := boundary_sum (p := p+1) (q := q+1) (by omega)
    (term (p := p+1) (q := q) w u v) (paired_term (p := p+1) (q := q) w u v)
  rw [left_sum, right_sum, Fintype.sum_prod_type] at h
  exact h

end HigherToposTheory.WielandTower.GridBoundary
