module

public import HigherToposTheory.Chapter7.WielandTwoFormula
import HigherToposTheory.Chapter7.WielandTwoOne

public section

open CategoryTheory
open scoped Simplicial

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane SimplicialSteenrod

/-- The third square multiplies the first squares on the tetrahedra 0123 and 3456. -/
theorem two_right {m : SimplexCategory} (c : (⦋2⦌ ⟶ m) → ZMod 2) (β : ⦋6⦌ ⟶ m) :
    steenrodSqFun 3 3 (steenrodSqFun 1 2 c) β = twoRight (triVal c β) := by
  refine (cupKFun_zero_eq_awCup (steenrodSqFun 1 2 c) (steenrodSqFun 1 2 c) β).trans ?_
  rw [one_two, one_two, add_mul, mul_add, mul_add, ← add_assoc]
  simp only [twoRight, mul_assoc, triVal, Nat.reduceLT, Nat.reduceLeDiff, and_self,
    ↓reduceDIte, ← Category.assoc]
  congr <;> ext i <;> fin_cases i <;> rfl

end HigherToposTheory.WielandTower
