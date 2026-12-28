module

import all HigherToposTheory.Chapter7.WielandWeightBase
import all HigherToposTheory.Chapter7.CyclicNerveSquares
import all HigherToposTheory.Chapter7.SimplicialSteenrodSquares

open CategoryTheory CategoryTheory.Limits SSet
open scoped Simplicial
namespace HigherToposTheory.WielandTower.ShuffleWeight
open SimplicialEilenbergMacLane SimplicialSteenrod ClassifyingSteenrod

variable {i : ℕ}

private theorem restore_slots (g : Gaps i) (h : interior g) :
    restore (takeSlots g 0) (takeSlots g 1) = g := by
  funext r
  let j : Fin (i+1) := ⟨min r.val i, by omega⟩
  -- The last gap is read from the right of the last cut, all others from the left.
  have readSlot (o : ℕ) (ho : r.val % 2 = o) : takeSlots g o j = portion g r := by
    unfold takeSlots
    have hj : j.val = min r.val i := rfl
    split <;> congr 1 <;> apply Fin.ext <;> simp only [Fin.val_castSucc, Fin.val_succ] <;>
      omega
  have selected : (if r.val % 2 = 0 then takeSlots g 0 j else takeSlots g 1 j) =
      portion g r := by
    split <;> apply readSlot <;> omega
  unfold restore
  dsimp only
  rw [selected]
  unfold portion
  split
  · rfl
  · exact Nat.mul_div_cancel' (even_iff_two_dvd.mp (h r (by omega) (by omega)))

private theorem restore_interior (u v : Slots i) : interior (restore u v) := by
  intro r hr hi
  unfold restore
  rw [ite_eq_right (by omega)]
  exact even_two_mul _

end HigherToposTheory.WielandTower.ShuffleWeight
