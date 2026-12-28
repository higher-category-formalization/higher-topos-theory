module

public import HigherToposTheory.Chapter7.WielandTriSum

/-!
# The first three possible contributions to a triangular sum
-/

public section

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane SimplicialSteenrod

variable {G : Type} [AddCommGroup G] [Module (ZMod 2) G]

/-- At index `r + 2`, only the last three entries can contribute if `T` vanishes below `r`. -/
theorem triSum_three (T : ℕ → G) (r : ℕ) (hz : ∀ s, s < r → T s = 0) :
    triSum T (r + 2) = T (r + 2) + ((r + 1 : ℕ) : ZMod 2) • T (r + 1) +
      (r.choose 2 : ZMod 2) • T r := by
  rw [triSum, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_eq_zero (fun s hs => by rw [hz s (Finset.mem_range.mp hs), smul_zero])]
  simp only [zero_add, Nat.add_sub_cancel_left, show r + 2 - (r + 1) = 1 by omega,
    Nat.choose_one_right, Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, one_smul]
  ac_rfl

end HigherToposTheory.WielandTower
