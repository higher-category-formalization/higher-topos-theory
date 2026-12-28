module

import HigherToposTheory.Chapter7.WielandComposeFamily

/-!
# A flipped outer cut on the interval with unequal inner shifts
-/

open CategoryTheory SSet
open scoped Simplicial
namespace HigherToposTheory.WielandTower.FourOp.Specialize

example :
    (innerFamily 1 1 ⦋1⦌ 1 ≫ tensorRaise (innerFamily 1 0 ⦋1⦌) (innerFamily 0 1 ⦋1⦌)
      (show 1+1+(1+0) = 2+1 by rfl)) (leaf (𝟙 ⦋1⦌)) =
    fourCut 1 1 0 (n := 2) rfl 1 0 1 (𝟙 ⦋1⦌) := by
  rw [ModuleCat.comp_apply, innerFamily_leaf]
  exact tensorRaise_innerCut 1 1 0 rfl 1 0 1 (𝟙 ⦋1⦌)

end HigherToposTheory.WielandTower.FourOp.Specialize
