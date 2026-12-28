module

public import HigherToposTheory.Chapter7.WielandTriSum

public section

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane SimplicialSteenrod

variable {G : Type} [AddCommGroup G] [Module (ZMod 2) G]

/-- If the entries vanish above `n`, the triangular sums vanish above `2 * n`. -/
theorem triSum_high (T : ℕ → G) (n j : ℕ) (ht : ∀ s, n < s → T s = 0) (hj : 2 * n < j) :
    triSum T j = 0 := by
  unfold triSum
  refine Finset.sum_eq_zero fun s _ => ?_
  by_cases hs : n < s
  · rw [ht s hs, smul_zero]
  · rw [Nat.choose_eq_zero_of_lt (show s < j - s by omega), Nat.cast_zero, zero_smul]

end HigherToposTheory.WielandTower
