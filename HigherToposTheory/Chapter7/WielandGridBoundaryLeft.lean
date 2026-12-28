module

public import HigherToposTheory.Chapter7.WielandGridBoundaryRight
public import HigherToposTheory.Chapter7.WielandGridBoundarySwap
public import HigherToposTheory.Chapter7.WielandGridBoundaryFace

/-!
# The left boundary contribution of a shuffle
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.GridBoundary

open GridPath GridPartition

variable {X Y : SSet.{0}} {p q : ℕ}

open scoped Classical in
/-- Sum the faces missing a vertex in the first projection by transposing the grid. -/
theorem left_sum (w : Weight X Y) (u : X _⦋p + 1⦌) (v : Y _⦋q + 1⦌) :
    (∑ t : {t : Flag (q + 1) (p + 1) // LoneR t},
      term (p := p + 1) (q := q) w u v ((transpose (p + 1) (q + 1)).symm t.val)) =
    ∑ k : Fin (p + 2), ∑ b : Grid p (q + 1),
      read (p := p) (q := q + 1) w (X.δ k u) v b := by
  simp_rw [term_swap (p := p) (q := q) w u v]
  rw [right_sum (p := q + 1) (q := p)]
  exact Finset.sum_congr rfl fun k _ =>
    sum_swap (p := p) (q := q + 1) w (X.δ k u) v

end HigherToposTheory.WielandTower.GridBoundary
