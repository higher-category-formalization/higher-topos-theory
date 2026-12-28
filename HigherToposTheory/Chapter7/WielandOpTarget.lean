module

public import HigherToposTheory.Chapter7.WielandOpBase

/-!
# The target differential of four-output operations
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory SSet

namespace HigherToposTheory.WielandTower.FourOp

variable {k : ℕ}

/-- Two successive target differentials vanish after any component of the operation. -/
theorem target_sq (z : Raw (k+1)) (m : SimplexCategory) (i : ℕ) :
    z m (i+1) ≫ (T m).d (k+1+(i+1)) (k+(i+1)) ≫ (T m).d (k+(i+1)) (k+i) = 0 := by
  rw [HomologicalComplex.d_comp_d, comp_zero]

/-- On vertices only the target differential contributes to the boundary. -/
theorem bd_vertex (z : Raw (k+1)) (m : SimplexCategory) :
    bd z m 0 = z m 0 ≫ (T m).d (k+1+0) (k+0) := by
  simp only [bd, lower, add_zero]

end HigherToposTheory.WielandTower.FourOp
