module

public import HigherToposTheory.Chapter7.WielandOpClosed

/-!
# The differential squares to zero on four-output operations
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory SSet

namespace HigherToposTheory.WielandTower.FourOp

variable {k : ℕ}

/-- The boundary squares to zero even before imposing naturality. -/
theorem bd_bd (z : Raw (k+2)) : bd (bd z) = 0 := by
  funext m i
  cases i with
  | zero =>
    change bd (bd z) m 0 = 0
    rw [bd_vertex, bd_vertex, Category.assoc, HomologicalComplex.d_comp_d, comp_zero]
  | succ i =>
    change bd z m (i+1) ≫ (T m).d (k+1+(i+1)) (k+(i+1)) +
      lower (bd z) m (i+1) = 0
    -- Transport the commutation equation to degree k+(i+1) before cancelling.
    rw [lower, ← Category.assoc, ← bd_comm, Category.assoc,
      HomologicalComplex.d_comp_XIsoOfEq_hom]
    exact ZModModule.add_self _

end HigherToposTheory.WielandTower.FourOp
