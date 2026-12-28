module

public import HigherToposTheory.Chapter7.WielandAWFaces
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Splitting the Alexander–Whitney coboundary sum
-/

public section

namespace HigherToposTheory.WielandTower

/-- Split the alternating sum at vertex `p + 1`. Restarting the signs at this
vertex contributes the factor `-(-1)^p` on the right. -/
theorem aw_split (p q : ℕ) (f : Fin (p + q + 2) → ℤ) :
    (∑ i, ((-1 : ℤ) ^ i.val) • f i) =
      (∑ i : Fin (p + 1), ((-1 : ℤ) ^ i.val) • f (awLeftIndex p q i)) -
        (-1 : ℤ) ^ p * ∑ j : Fin (q + 1), ((-1 : ℤ) ^ j.val) • f (awRightIndex p q j) := by
  have h : p + 1 + (q + 1) = p + q + 2 := by omega
  rw [← Fin.sum_congr' (fun i => ((-1 : ℤ) ^ i.val) • f i) h, Fin.sum_univ_add,
    sub_eq_add_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun j _ => ?_)
  change ((-1 : ℤ) ^ (p + 1 + j.val)) • f (awRightIndex p q j) = _
  simp only [pow_add, pow_one, Int.zsmul_eq_mul, mul_neg_one, neg_mul, mul_assoc]

end HigherToposTheory.WielandTower
