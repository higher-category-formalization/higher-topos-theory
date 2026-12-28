module

public import HigherToposTheory.Chapter7.WielandAdemAt

/-!
# Automatic cases of the Adem relations

For the universal tests in the approach to
[HTT Warning 7.2.2.31](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=754),
only positive left indices and right indices at most the input degree need testing.
Both reductions hold even without the bound `a < 2 * b`.
-/

@[expose] public section

namespace HigherToposTheory.WielandUnstableSquares

/-- If the right square is unstable, every term on the other side vanishes too.
Indeed, `2 * j ≤ a` implies `n + j < a + b - j`. -/
theorem SquareAction.ademAt_of_lt {M : SquareAction} {a b n : ℕ} (h : n < b)
    (x : M.grade n) : M.AdemAt a b n x := by
  unfold AdemAt
  rw [M.unstable h, map_zero]
  symm
  refine Finset.sum_eq_zero fun j _ => ?_
  suffices ∀ d (e : n + j.val + (a + b - j.val) = d),
      M.composite (a + b - j.val) j.val n d e x = 0 by
    rw [this, smul_zero]
  intro d e
  subst d
  exact M.unstable (by omega) _

/-- With left index zero the sole term has coefficient one and inner square `Sq⁰`. -/
theorem SquareAction.ademAt_zero (M : SquareAction) (b n : ℕ) (x : M.grade n) :
    M.AdemAt 0 b n x := by
  simp [AdemAt, M.sq_zero]
  change M.sq b n x = M.sq b n (M.sq 0 n x)
  rw [M.sq_zero]

end HigherToposTheory.WielandUnstableSquares
