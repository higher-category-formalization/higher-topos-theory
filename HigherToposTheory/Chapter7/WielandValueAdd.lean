module

public import HigherToposTheory.Chapter7.WielandOperationRealization

/-!
# Additivity of shifted operation values

For HTT Warning 7.2.2.31, fix the input tuple and vary the homogeneous
free element. Above the shift its value is a linear monomial coefficient.
At and below the shift pointedness forces every value to vanish.
-/

public section

namespace HigherToposTheory.WielandTower

open WielandUnstableSquares.TensorResolution

variable {ι : Type} (d : ι → ℕ) (t k : ℕ)

/-- The zero operation has zero coefficient on every input tuple. -/
theorem opValue_zero (a : PositiveTuple (fun i => d i - t)) :
    (opValue d t k 0 a).val = 0 := by
  rw [opValue, map_zero, ← shiftCoordinate_zero t k, Equiv.symm_apply_apply]

/-- Adding operations adds their coefficients, including in truncated degrees. -/
theorem opValue_add (v w : (freeOn d).grade k) (a : PositiveTuple (fun i => d i - t)) :
    (opValue d t k (v + w) a).val = (opValue d t k v a).val + (opValue d t k w a).val := by
  by_cases h : t < k
  · simp only [← shiftCoordinate_eval t k h, opValue, Equiv.apply_symm_apply, map_add]
  · have hz := Nat.sub_eq_zero_of_le (le_of_not_gt h)
    rw [(opValue d t k (v + w) a).property hz, (opValue d t k v a).property hz,
      (opValue d t k w a).property hz, add_zero]

/-- The zero operation has zero loop coefficient. -/
theorem loopValue_zero (a : LoopTuple d t) : (loopValue d t k 0 a).val = 0 :=
  opValue_zero d (t + 1) k (loopShift d t a)

/-- Loop coefficients add by evaluating one shift higher. -/
theorem loopValue_add (v w : (freeOn d).grade k) (a : LoopTuple d t) :
    (loopValue d t k (v + w) a).val = (loopValue d t k v a).val + (loopValue d t k w a).val :=
  opValue_add d (t + 1) k v w (loopShift d t a)

end HigherToposTheory.WielandTower
