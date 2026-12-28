module

public import HigherToposTheory.Chapter7.WielandTwoFormula

/-!
# The top square of a degree-two cochain on a four-simplex
-/

public section

open CategoryTheory
open scoped Simplicial

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane SimplicialSteenrod

/-- The Alexander–Whitney square evaluates on the two triangles meeting at vertex two. -/
theorem top_two {m : SimplexCategory} (c : (⦋2⦌ ⟶ m) → ZMod 2) (β : ⦋4⦌ ⟶ m) :
    steenrodSqFun 2 2 c β = triVal c β 0 1 2 * triVal c β 2 3 4 := by
  refine (cupKFun_zero_eq_awCup c c β).trans ?_
  rw [triVal, dite_eq_left (by decide), triVal, dite_eq_left (by decide)]
  congr 3 <;> ext i <;> fin_cases i <;> rfl

end HigherToposTheory.WielandTower
