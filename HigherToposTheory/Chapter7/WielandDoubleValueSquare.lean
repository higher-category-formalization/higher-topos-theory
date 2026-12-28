module

public import HigherToposTheory.Chapter7.WielandDoubleValue
public import HigherToposTheory.Chapter7.WielandValueSquare

/-!
# Squares on double-loop coefficients

For HTT Warning 7.2.2.31, the square test on double loops uses the
single-loop calculation at the next shift, including truncated inputs.
-/

public section

namespace HigherToposTheory.WielandTower

open WielandUnstableSquares.TensorResolution

variable {ι : Type} (d : ι → ℕ) (t k i : ℕ) (v : (freeOn d).grade k)

/-- The binomial action on double loops uses the degree after both loop shifts. -/
theorem doubleValue_sq (a : DoubleTuple d t) :
    (doubleValue d t (k + i) ((freeOn d).sq i k v) a).val =
      ((k - t - 1 - 1).choose i : ZMod 2) * (doubleValue d t k v a).val := by
  conv_rhs => lhs; rw [Nat.sub_sub k t 1]
  rw [doubleValue_val, doubleValue_val, loopValue_sq]

/-- An input below the shift contributes zero even if its square lands above it. -/
theorem doubleValue_sq_low (a : DoubleTuple d t) (hk : k < t) :
    (doubleValue d t (k + i) ((freeOn d).sq i k v) a).val = 0 := by
  rw [doubleValue_val]
  exact loopValue_sq_low d (t + 1) k i v (doubleShift d t a) (Nat.lt_succ_of_lt hk)

end HigherToposTheory.WielandTower
