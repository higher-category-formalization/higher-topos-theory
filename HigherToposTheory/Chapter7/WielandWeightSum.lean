module

import all HigherToposTheory.Chapter7.WielandWeightBase
import all HigherToposTheory.Chapter7.CyclicNerveSquares
import all HigherToposTheory.Chapter7.SimplicialSteenrodSquares

open CategoryTheory CategoryTheory.Limits SSet
open scoped Simplicial

namespace HigherToposTheory.WielandTower.ShuffleWeight
open SimplicialEilenbergMacLane SimplicialSteenrod ClassifyingSteenrod

variable {i : ℕ}

/-- Each endpoint contributes once and the two portions of each interior gap
recombine to give its full length. -/
private theorem slots_sum (g : Gaps i) (h : interior g) (o : ℕ) (ho : o ≤ 1) :
    ∑ j, takeSlots g o j = colorSum g o := by
  let part (r : Fin (i+2)) := if r.val % 2 = o then portion g r else 0
  have splitSlot (j : Fin (i+1)) :
      takeSlots g o j = part j.castSucc + part j.succ := by
    simp only [takeSlots, part, Fin.val_castSucc, Fin.val_succ]
    split_ifs <;> omega
  simp only [splitSlot, Finset.sum_add_distrib, colorSum, Finset.sum_filter]
  rw [Fin.sum_univ_succ (fun j : Fin (i+1) => part j.castSucc),
    Fin.sum_univ_castSucc (fun j : Fin (i+1) => part j.succ)]
  conv => rhs; rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  rw [add_assoc, ← add_assoc (∑ j : Fin i, part j.succ.castSucc),
    ← Finset.sum_add_distrib]
  congr 1
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    have ⟨k, hk⟩ := h j.castSucc.succ (by simp) (by simp)
    rw [← Fin.succ_castSucc]
    simp [part, portion, ne_of_lt j.isLt, hk]
    split <;> omega
  · simp [part, portion]

end HigherToposTheory.WielandTower.ShuffleWeight
