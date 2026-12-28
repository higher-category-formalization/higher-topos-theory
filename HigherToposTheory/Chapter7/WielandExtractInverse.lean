module

public import HigherToposTheory.Chapter7.WielandExtractLow
public import HigherToposTheory.Chapter7.WielandExtractLucas

/-!
# Inverting the lower triangular sum

The chosen weight makes each coefficient below the diagonal a binomial
coefficient whose upper index is the binary complement of its lower index.
-/

public section

namespace HigherToposTheory.WielandTower.Extract

open WielandUnstableSquares

variable {G : Type} [AddCommGroup G] [Module (ZMod 2) G]

/-- The weighted combination of reversed rows recovers the entry at `m`. -/
theorem inverse (T : ℕ → G) (k n m : ℕ) (hm : m ≤ n) (hk : n < 2^k) :
    (∑ s ∈ Finset.range (n+1), coeff (2^k-1-m) m (fun r => m-r) s • T s) = T m := by
  rw [Finset.sum_eq_single_of_mem m (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))]
  · simp [low]
  · intro s _ hne
    rw [low]
    split
    · rw [show 2^k-1-m+s = 2^k-1-(m-s) by omega,
        complement k (m-s) (by omega) (by omega), zero_smul]
    · exact zero_smul _ _

end HigherToposTheory.WielandTower.Extract
