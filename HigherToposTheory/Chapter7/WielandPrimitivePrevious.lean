module

public import HigherToposTheory.Chapter7.WielandOpComplex
public import HigherToposTheory.Chapter7.WielandModelFill

/-!
# Induction on the input degree of a natural primitive

The boundary in input degree `i` involves only degrees `i` and `i - 1`.
At each step we retain the residual equation in the preceding degree.
-/

@[expose] public section
open CategoryTheory CategoryTheory.Limits SSet MonoidalCategory
open scoped Simplicial

namespace HigherToposTheory.WielandTower.FourOp.Primitive
open Exchange

variable {k : ℕ}

/-- The residual vanishes in the preceding input degree, with no condition at zero. -/
def Prev (r : Raw (k+1)) (i : ℕ) : Prop :=
  ∀ m j, i = j+1 → r m j = 0

/-- A natural partial primitive ready for the correction in input degree `i`. -/
abbrev State (z : Raw (k+1)) (i : ℕ) :=
  { h : Raw (k+2) // Natural h ∧ Prev (z - bd h) i }

/-- Subtracting the boundary of any partial primitive preserves closedness. -/
theorem residual_closed (z : Raw (k+1)) (hc : bd z = 0) (h : Raw (k+2)) :
    bd (z - bd h) = 0 := by
  change bdLinear k (z - bd h) = 0
  rw [map_sub]
  change bd z - bd (bd h) = 0
  rw [hc, bd_bd, sub_zero]

end HigherToposTheory.WielandTower.FourOp.Primitive
