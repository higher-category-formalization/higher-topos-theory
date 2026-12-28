module

public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
# The shared face in the Alexander–Whitney differential

For the first-square Cartan formula in the approach to HTT Warning 7.2.2.31,
we need the signs of the integral coboundary before reduction modulo two.
-/

namespace HigherToposTheory.WielandTower

/-- Completing the two alternating sums adds the shared face twice, with
opposite signs from the last face of the front and the first face of the back. -/
public theorem aw_seam_sum (p q : ℕ) (a : Fin (p + 2) → ℤ) (b : Fin (q + 2) → ℤ) :
    (∑ i : Fin (p + 1), ((-1 : ℤ) ^ i.val) • (a i.castSucc * b 0)) -
      (-1 : ℤ) ^ p * (∑ j : Fin (q + 1),
        ((-1 : ℤ) ^ j.val) • (a (Fin.last (p + 1)) * b j.succ)) =
    (∑ i, ((-1 : ℤ) ^ i.val) • a i) * b 0 +
      (-1 : ℤ) ^ p * (a (Fin.last (p + 1)) * ∑ j, ((-1 : ℤ) ^ j.val) • b j) := by
  conv_rhs =>
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ (fun j => ((-1 : ℤ) ^ j.val) • b j)]
  simp only [smul_eq_mul, Fin.val_castSucc, Fin.val_last, Fin.val_zero, Fin.val_succ,
    pow_zero, one_mul, pow_succ, mul_neg_one, neg_mul, Finset.sum_neg_distrib]
  simp_rw [← mul_assoc, mul_comm _ (a (Fin.last (p + 1))), mul_assoc (a (Fin.last (p + 1)))]
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  ring

end HigherToposTheory.WielandTower
