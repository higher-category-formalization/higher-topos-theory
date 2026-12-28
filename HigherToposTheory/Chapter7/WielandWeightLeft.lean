module

import all HigherToposTheory.Chapter7.WielandWeightBase
import all HigherToposTheory.Chapter7.CyclicNerveSquares
import all HigherToposTheory.Chapter7.SimplicialSteenrodSquares

open CategoryTheory CategoryTheory.Limits SSet
open scoped Simplicial

namespace HigherToposTheory.WielandTower.ShuffleWeight
open SimplicialEilenbergMacLane SimplicialSteenrod ClassifyingSteenrod

private theorem slots_left {i : ℕ} (u v : Slots i) (hu : u ∘ mate i 0 = u) :
    takeSlots (restore u v) 0 = u := by
  have recover (r : Fin (i+2)) (hr : r.val % 2 = 0) :
      portion (restore u v) r = u ⟨min r.val i, by omega⟩ := by
    simp only [portion, restore, hr, ite_true]
    split <;> simp
  funext j
  by_cases hj : j.val % 2 = 0
  · simp only [takeSlots, hj, ↓reduceIte]
    rw [recover j.castSucc hj]
    simp [Nat.min_eq_left (show j.val ≤ i by omega)]
  · simp only [takeSlots, hj, ↓reduceIte]
    rw [recover j.succ (by simp only [Fin.val_succ]; omega)]
    simpa only [Function.comp_apply, mate, hj, ↓reduceIte, Fin.val_succ] using congrFun hu j

end HigherToposTheory.WielandTower.ShuffleWeight
