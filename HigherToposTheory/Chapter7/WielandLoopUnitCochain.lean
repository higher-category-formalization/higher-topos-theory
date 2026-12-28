module

public import HigherToposTheory.Chapter7.WielandLoopUnitShift
public import HigherToposTheory.Chapter7.WielandLoopUnitTuple

/-!
# The loop unit on cyclic cochains

The shifted product represents a cochain at the successor stage. Its image
under the loop unit is the loop class used by the connecting map, including
when truncation forces a generator coefficient to vanish.
-/

public section

namespace HigherToposTheory.WielandTower

open WielandUnstableSquares WielandUnstableSquares.TensorResolution ClassifyingSteenrod

/-- The loop unit carries the class detected by a cochain to its loop representative. -/
theorem push_loopUnit_cochain (M : UnstableModule) (s t : ℕ)
    (a : ((projectiveResolution M).P (s + 1)).Hom (positivePolynomialTensor (single (s + 1 + t)))) :
    pushClass (shiftLoopUnit _ _ (loopUnit_degrees M s t))
      (shiftLoopUnit_point _ _ (loopUnit_degrees M s t))
      ((cyclicDetection M (s + 1) (s + 1 + t)).symm a) = loopCochain M s t a := by
  have h := push_shiftLoopUnit _ _ (loopUnit_degrees M s t)
    (cyclicClassEquiv _ ((cyclicDetection M (s + 1) (s + 1 + t)).symm a))
    (loopCoefficientEquiv M s t a) (loopUnit_coeff M s t a)
  rw [Equiv.symm_apply_apply] at h
  exact h

end HigherToposTheory.WielandTower
