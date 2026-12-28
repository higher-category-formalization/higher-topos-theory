module

public import HigherToposTheory.Chapter7.WielandOpBase

public section
open CategoryTheory CategoryTheory.Limits SSet MonoidalCategory

namespace HigherToposTheory.WielandTower.FourOp

variable {k : ℕ}

/-- The source differential contributes no square term to the boundary of a family. -/
theorem source_sq (z : Raw (k+1)) (m : SimplexCategory) (i : ℕ) :
    (K.obj m).d (i+1) i ≫ lower z m i = 0 := by
  cases i <;> simp [lower]

end HigherToposTheory.WielandTower.FourOp
