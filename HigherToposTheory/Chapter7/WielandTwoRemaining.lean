module

public import HigherToposTheory.Chapter7.WielandPowerReduction
import HigherToposTheory.Chapter7.WielandTwoRelation

/-!
# The remaining power tests start in degree three

In degree two the inequalities force both indices to be two. The
relative cochain calculation supplies that case.
-/

public section

namespace HigherToposTheory.WielandTower

/-- Only powers of two acting after a square on an input of degree
at least three remain to be checked. -/
theorem remainingAdem_iff_above_two :
    RemainingAdem ↔ ∀ k b n : ℕ, 1 ≤ k → 2 ^ k < 2 * b → 2 ≤ b → b ≤ n → 3 ≤ n →
      UniversalAdem (2 ^ k) b n := by
  rw [remainingAdem_iff_powers]
  constructor
  · exact fun h k b n hk hab hb hn _ => h k b n hk hab hb hn
  intro h k b n hk hab hb hn
  by_cases high : 3 ≤ n
  · exact h k b n hk hab hb hn high
  obtain rfl : n = 2 := by omega
  obtain rfl : b = 2 := by omega
  have small : k < 2 := by
    by_contra! le
    exact (Nat.not_le_of_gt hab) (Nat.pow_le_pow_right (by decide : 0 < 2) le)
  obtain rfl : k = 1 := by omega
  exact universalAdem_two_two

end HigherToposTheory.WielandTower
