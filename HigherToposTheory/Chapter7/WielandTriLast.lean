module

public import HigherToposTheory.Chapter7.WielandTriSum

public section

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane SimplicialSteenrod

variable {G : Type} [AddCommGroup G] [Module (ZMod 2) G]

/-- At the mirror of the last symmetry index, only the two highest entries can contribute. -/
theorem triSum_last (T : ℕ → G) (n : ℕ) (ht : ∀ s, n < s → T s = 0) (hn : 2 ≤ n) :
    triSum T (2 * n - 2) = T (n - 1) + (n.choose 2 : ZMod 2) • T n := by
  have hsub : {n - 1, n} ⊆ Finset.range (2 * n - 2 + 1) := by
    intro s hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    exact Finset.mem_range.mpr (by omega)
  unfold triSum
  rw [← Finset.sum_subset hsub, Finset.sum_pair (by omega : n - 1 ≠ n)]
  · rw [show 2 * n - 2 - (n - 1) = n - 1 by omega, Nat.choose_self,
      Nat.cast_one, one_smul, show 2 * n - 2 - n = n - 2 by omega, Nat.choose_symm hn]
  · intro s _ hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    by_cases h : n < s
    · rw [ht s h, smul_zero]
    · rw [Nat.choose_eq_zero_of_lt (by omega : s < 2 * n - 2 - s), Nat.cast_zero, zero_smul]

end HigherToposTheory.WielandTower
