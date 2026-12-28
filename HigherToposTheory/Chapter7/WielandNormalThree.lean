module

public import HigherToposTheory.Chapter7.WielandNormalTwo

/-!
# Admissible triples of squares

For the smaller-index reduction in HTT Warning 7.2.2.31, a triple whose indices
already satisfy the doubling bounds needs only the identity square removed.
-/

namespace HigherToposTheory.WielandTower

open WielandUnstableSquares

/-- A triple satisfying the doubling bounds lies in the admissible span, even
when one or both of the inner indices are zero. -/
public theorem normal_three (M : SquareAction) {n u k j : ℕ}
    (hu : 0 < u) (hk : 2 * k ≤ u) (hj : 2 * j ≤ k) (x : M.grade n) :
    M.sq u (n + j + k) (M.sq k (n + j) (M.sq j n x)) ∈ rawSpan M n (n + j + k + u) x := by
  rcases Nat.eq_zero_or_pos j with rfl | hpos
  · rw [M.sq_zero]
    exact normal_two M rfl hu hk x
  have hk' : 0 < k := by omega
  have ha : Admissible [u, k, j] := by
    simp [Admissible, hu, hk, hj, hk', hpos]
  have hm := rawWord_mem M n (n + j + k + u) [u, k, j] x ha (by simp; omega)
  have outer := rawWord_cons M n u [k, j] x
  rw [show n + [k, j].sum = n + j + k by simp; omega] at outer
  erw [outer, rawWord_cons M n k [j], rawWord_cons M n j [], rawWord_nil] at hm
  exact hm

end HigherToposTheory.WielandTower
