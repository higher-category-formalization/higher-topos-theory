module

public import HigherToposTheory.Chapter7.WielandOperationRealization

/-!
# Squares on shifted cyclic coefficients

For the realization of free operations in HTT Warning 7.2.2.31, the binomial
formula extends across the shift. Even if a square lands above the shift,
its value vanishes when its input lies in a trivial grade of the target.
Loop coefficients use the same calculation with the shift increased by one.
-/

public section

namespace HigherToposTheory.WielandTower

open WielandUnstableSquares WielandUnstableSquares.TensorResolution

variable {ι : Type} (d : ι → ℕ) (t k i : ℕ) (v : (freeOn d).grade k)

/-- Evaluation intertwines squares with the binomial action in degree `k - t`. -/
theorem opValue_sq (a : PositiveTuple (fun j => d j - t)) :
    (opValue d t (k + i) ((freeOn d).sq i k v) a).val =
      ((k - t).choose i : ZMod 2) * (opValue d t k v a).val := by
  by_cases hk : t < k
  · rw [← shiftCoordinate_eval t (k + i) (by omega), ← shiftCoordinate_eval t k hk]
    simp only [opValue, Equiv.apply_symm_apply, (tupleHomEquiv d t a).comm_sq]
    exact shiftedPolynomialEquiv_sq t k i hk _
  · rw [(opValue d t k v a).property (Nat.sub_eq_zero_of_le (le_of_not_gt hk)), mul_zero]
    have hz : (tupleHomEquiv d t a).map k v = 0 :=
      (shiftedPolynomial_trivial t k (le_of_not_gt hk)).elim _ _
    unfold opValue
    rw [(tupleHomEquiv d t a).comm_sq, hz, map_zero, ← shiftCoordinate_zero t (k + i),
      Equiv.symm_apply_apply]

/-- On loops the binomial action is one degree lower. -/
theorem loopValue_sq (a : LoopTuple d t) :
    (loopValue d t (k + i) ((freeOn d).sq i k v) a).val =
      ((k - t - 1).choose i : ZMod 2) * (loopValue d t k v a).val := by
  conv_rhs => lhs; rw [Nat.sub_sub]
  exact opValue_sq d (t + 1) k i v (loopShift d t a)

/-- A square of an input below the shift has zero cyclic coefficient. -/
theorem opValue_sq_low (a : PositiveTuple (fun j => d j - t)) (hk : k < t) :
    (opValue d t (k + i) ((freeOn d).sq i k v) a).val = 0 := by
  rw [opValue_sq, (opValue d t k v a).property (Nat.sub_eq_zero_of_le hk.le), mul_zero]

/-- A square of an input below the shift also has zero loop coefficient. -/
theorem loopValue_sq_low (a : LoopTuple d t) (hk : k < t) :
    (loopValue d t (k + i) ((freeOn d).sq i k v) a).val = 0 :=
  opValue_sq_low d (t + 1) k i v (loopShift d t a) (by omega)

end HigherToposTheory.WielandTower
