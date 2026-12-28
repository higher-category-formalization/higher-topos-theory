module

public import HigherToposTheory.Chapter7.WielandGridPathData

/-!
# Coordinate bounds for grid paths

The coordinates increase by a total of one at each step. Monotonicity of
either coordinate therefore bounds the increase of the other.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.GridPath

variable {p q : ℕ}

/-- The left coordinate increases by at most the number of steps taken. -/
theorem stepL (a : Grid p q) (i j : Fin (p + q + 1)) (h : i ≤ j) :
    (a.L j).val ≤ (a.L i).val + (j.val - i.val) := by
  have := a.mr h
  have hi := a.total i
  have hj := a.total j
  omega

/-- The right coordinate increases by at most the number of steps taken. -/
theorem stepR (a : Grid p q) (i j : Fin (p + q + 1)) (h : i ≤ j) :
    (a.R j).val ≤ (a.R i).val + (j.val - i.val) := by
  have := a.ml h
  have hi := a.total i
  have hj := a.total j
  omega

/-- Every path starts and ends at the two opposite corners of the grid. -/
theorem endpoints (a : Grid p q) :
    (a.L 0).val = 0 ∧ (a.R 0).val = 0 ∧
    (a.L (Fin.last _)).val = p ∧ (a.R (Fin.last _)).val = q := by
  have h₀ := a.total 0
  have hlast := a.total (Fin.last _)
  simp only [Fin.val_zero, Fin.val_last] at h₀ hlast
  omega

end HigherToposTheory.WielandTower.GridPath
