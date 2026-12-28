module

public import HigherToposTheory.Chapter7.WielandDoubleValue
public import HigherToposTheory.Chapter7.WielandValueAdd

/-!
# Double-loop coefficients of sums and generators

For HTT Warning 7.2.2.31, evaluating one shift higher gives the additive
laws on double loops. A free generator still selects its own coordinate,
including when the two shifts truncate its degree to zero.
-/

public section

namespace HigherToposTheory.WielandTower

open WielandUnstableSquares.TensorResolution

variable {ι : Type} (d : ι → ℕ) (t k : ℕ)

/-- The zero operation has zero double-loop coefficient. -/
theorem doubleValue_zero (a : DoubleTuple d t) : (doubleValue d t k 0 a).val = 0 :=
  loopValue_zero d (t + 1) k (doubleShift d t a)

/-- Double-loop coefficients add at a fixed input tuple. -/
theorem doubleValue_add (v w : (freeOn d).grade k) (a : DoubleTuple d t) :
    (doubleValue d t k (v + w) a).val =
      (doubleValue d t k v a).val + (doubleValue d t k w a).val :=
  loopValue_add d (t + 1) k v w (doubleShift d t a)

/-- A free generator reads the corresponding double-loop coordinate. -/
theorem doubleValue_gen (i : ι) (a : DoubleTuple d t) :
    (doubleValue d t (d i) (freeGen d i) a).val = (a i).val := by
  change (opValue d (t + 1 + 1) (d i) (freeGen d i)
    (loopShift d (t + 1) (doubleShift d t a))).val = (a i).val
  rw [opValue, tupleHomEquiv_gen, Equiv.symm_apply_apply]
  exact doubleShift_val d t a i

end HigherToposTheory.WielandTower
