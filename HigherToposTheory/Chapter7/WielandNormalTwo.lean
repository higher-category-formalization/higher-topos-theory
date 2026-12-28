module

public import HigherToposTheory.Chapter7.WielandRawSpan

/-!
# Admissible pairs of squares

In the reduction of the universal tests for HTT Warning 7.2.2.31, the
right side of an Adem relation consists of pairs with outer index at
least twice the inner index. The inner square of index zero acts as
the identity and must be omitted from the admissible word.
-/

namespace HigherToposTheory.WielandTower

open WielandUnstableSquares

/-- A pair in normal order belongs to the admissible span for any square action. -/
public theorem normal_two (M : SquareAction) {n D u j : ℕ} (h : n + j + u = D)
    (hu : 0 < u) (hj : 2 * j ≤ u) (x : M.grade n) :
    M.composite u j n D h x ∈ rawSpan M n D x := by
  subst D
  change M.sq u (n + j) (M.sq j n x) ∈ _
  rcases Nat.eq_zero_or_pos j with rfl | hpos
  · rw [M.sq_zero]
    have hm := rawWord_mem M n (n + u) [u] x (by simp [Admissible, hu]) (by simp)
    erw [rawWord_cons M n u [], rawWord_nil] at hm
    exact hm
  · have hm := rawWord_mem M n (n + j + u) [u, j] x
      (by simp [Admissible, hu, hj, hpos]) (by simp [Nat.add_assoc, Nat.add_comm u j])
    erw [rawWord_cons M n u [j], rawWord_cons M n j [], rawWord_nil] at hm
    exact hm

end HigherToposTheory.WielandTower
