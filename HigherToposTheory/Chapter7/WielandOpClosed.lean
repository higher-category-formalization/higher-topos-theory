module

public import HigherToposTheory.Chapter7.WielandOpTarget
public import HigherToposTheory.Chapter7.WielandOpSource
public import HigherToposTheory.Chapter7.WielandOpMixed

/-!
# Boundaries of four-output operations

The two square terms vanish, leaving the same mixed composite on both sides.
-/

public section

open CategoryTheory CategoryTheory.Limits SSet MonoidalCategory

namespace HigherToposTheory.WielandTower.FourOp

variable {k : ℕ}

/-- A boundary commutes with the differentials in every degree. -/
theorem bd_comm (z : Raw (k+1)) (m : SimplexCategory) (i : ℕ) :
    bd z m (i+1) ≫ (T m).d (k+(i+1)) (k+i) = (K.obj m).d (i+1) i ≫ bd z m i := by
  unfold bd
  rw [Preadditive.add_comp, Preadditive.comp_add, Category.assoc, target_sq,
    zero_add, source_sq, add_zero, mixed]

/-- In particular, a degree-one operation has a chain map as its boundary. -/
theorem bd_closed (z : Raw (k+1)) : Closed (bd z) :=
  fun _ => bd_comm z

end HigherToposTheory.WielandTower.FourOp
