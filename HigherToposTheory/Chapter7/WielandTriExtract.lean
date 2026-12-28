module

public import HigherToposTheory.Chapter7.WielandTriSum
import HigherToposTheory.Chapter7.WielandTriEdge
import HigherToposTheory.Chapter7.WielandTriInitial
import HigherToposTheory.Chapter7.WielandTriLast
import HigherToposTheory.Chapter7.WielandTriLinear
import HigherToposTheory.Chapter7.WielandTriLow
import HigherToposTheory.Chapter7.WielandTriParity
import HigherToposTheory.Chapter7.WielandTriThree

/-!
# Extracting the last three terms

At distance at least two from the top degree, the reflected sums first
reach the support of the sequence at index `r = n - b - 2`. The next
two equations determine the desired relation by elimination.
-/

public section

namespace HigherToposTheory.WielandTower

/-- The three surviving rows give the coefficient of the top entry. -/
theorem tri_extract {G : Type} [AddCommGroup G] [Module (ZMod 2) G]
    (T : ℕ → G) (b n r : ℕ) (hb : 2 ≤ b) (hn : n = b + r + 2)
    (ht : ∀ s, n < s → T s = 0) (hs : TriSymmetry T n (r + 2)) :
    T (r + 2) = T (n - 1) + ((b - 1).choose 2 : ZMod 2) • T n := by
  have h : 2 ≤ n := by omega
  have hz := tri_initial T n r h ht hs
  have hx := hs r (by omega)
  have hy := hs (r + 1) (by omega)
  have hz' := hs (r + 2) le_rfl
  rw [triSum_low T r hz, show 2*n-2+(r+2)-r = 2*n by omega, triSum_edge T n ht] at hx
  rw [triSum_next T r hz, show 2*n-2+(r+2)-(r+1) = 2*n-1 by omega,
    triSum_near T n ht h] at hy
  rw [triSum_three T r hz, Nat.add_sub_cancel, triSum_last T n ht h] at hz'
  rw [Nat.cast_add, Nat.cast_one] at hz'
  refine tri_linear _ _ _ _ _ _ _ _ _ _ hx hy hz' ?_
  rw [hn, ← Nat.cast_one (R := ZMod 2), ← Nat.cast_add]
  exact tri_parity b r hb

end HigherToposTheory.WielandTower
