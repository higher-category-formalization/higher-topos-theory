module

import all HigherToposTheory.Chapter7.WielandWeightBase
import all HigherToposTheory.Chapter7.CyclicNerveSquares
import all HigherToposTheory.Chapter7.SimplicialSteenrodSquares

open CategoryTheory CategoryTheory.Limits SSet
open scoped Simplicial

namespace HigherToposTheory.WielandTower.ShuffleWeight

open ClassifyingSteenrod SimplicialSteenrod SimplicialEilenbergMacLane

variable {i : ℕ}

/-- Restoring paired odd slots and reading them back recovers the right tuple. -/
private theorem slots_right (u v : Slots i) (hv : v ∘ mate i 1 = v) :
    takeSlots (restore u v) 1 = v := by
  have odd (r : Fin (i + 2)) (hr : r.val % 2 ≠ 0) :
      portion (restore u v) r = v ⟨min r.val i, by omega⟩ := by
    simp only [portion, restore, ite_eq_right hr]
    split
    · rfl
    · exact Nat.mul_div_cancel_left _ (by decide)
  funext j
  unfold takeSlots
  split
  · rw [odd _ (by simp only [Fin.val_castSucc]; omega)]
    exact congrArg v (Fin.ext (min_eq_left (Nat.le_of_lt_succ j.isLt)))
  · rw [odd _ (by simp only [Fin.val_succ]; omega)]
    simpa only [Fin.val_succ, Function.comp_apply, mate, ite_eq_right ‹j.val % 2 ≠ 1›] using
      congrFun hv j

end HigherToposTheory.WielandTower.ShuffleWeight
