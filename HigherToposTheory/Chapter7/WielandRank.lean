module

public import HigherToposTheory.Chapter7.SimplicialSteenrodSquares
import Mathlib.Order.Interval.Finset.Fin

@[expose] public section

namespace HigherToposTheory.WielandTower

open SimplicialSteenrod

/-- The overlap of the two faces obtained by omitting vertices `j` and `k`. -/
def omitTwo {n : ℕ} (j k : Fin (n + 2)) := (Finset.univ.erase j).erase k

variable {n : ℕ} {j k : Fin (n + 2)}

theorem omitTwo_card (h : j < k) : (omitTwo j k).card = n := by
  rw [omitTwo, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h.ne', Finset.mem_univ k⟩),
    Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
  omega

theorem rankBefore_omitTwo_left (h : j < k) :
    rankBefore (omitTwo j k) j = j.val := by
  rw [rankBefore, omitTwo, Finset.filter_erase, Finset.filter_erase, Finset.filter_gt_eq_Iio,
    Finset.erase_eq_of_notMem (by simp [h.le]), Finset.erase_eq_of_notMem (by simp),
    Fin.card_Iio]

theorem rankBefore_omitTwo_right (h : j < k) :
    rankBefore (omitTwo j k) k = k.val - 1 := by
  rw [rankBefore, omitTwo, Finset.filter_erase, Finset.filter_erase, Finset.filter_gt_eq_Iio,
    Finset.erase_eq_of_notMem (by simp), Finset.card_erase_of_mem (Finset.mem_Iio.mpr h),
    Fin.card_Iio]

end HigherToposTheory.WielandTower
