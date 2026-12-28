module

public import HigherToposTheory.Chapter7.WielandShiftedPullback

/-!
# Comparison after shifting pointed cohomology

For HTT Warning 7.2.2.31, the comparison conditions of Miller (1.6) pass
to a common shift. A shifted class is a function on proofs of `t ≤ k`, so
the same argument covers the empty domain below the shift.
-/

public section

open scoped Simplicial

namespace HigherToposTheory.WielandTower

open WielandUnstableSquares

/-- Shifting preserves surjectivity of the composite and detection of zero
by restriction to the original target on the image of base pullback. -/
theorem comparison_shift {X V Z : SSet.{0}} {x : X _⦋0⦌} {v : V _⦋0⦌} {z : Z _⦋0⦌}
    (π : PMap v x) (j : PMap z v) (t : ℕ)
    (hx : (pointedSquares x).Adem) (hv : (pointedSquares v).Adem)
    (hz : (pointedSquares z).Adem)
    (hsur : ∀ n, Function.Surjective ((pointPullLinear j n).comp (pointPullLinear π n)))
    (hker : ∀ n a, pointPullLinear j n (pointPullLinear π n a) = 0 → pointPullLinear π n a = 0) :
    (∀ k, Function.Surjective (((shiftedPullback j t hz hv).map k).comp
      ((shiftedPullback π t hv hx).map k))) ∧
    ∀ k a, (shiftedPullback j t hz hv).map k ((shiftedPullback π t hv hx).map k a) = 0 →
      (shiftedPullback π t hv hx).map k a = 0 := by
  constructor
  · intro k
    exact (hsur (k - t)).comp_left (α := t ≤ k)
  · intro k a ha
    funext h
    exact hker (k - t) (a h) (congrFun ha h)

end HigherToposTheory.WielandTower
