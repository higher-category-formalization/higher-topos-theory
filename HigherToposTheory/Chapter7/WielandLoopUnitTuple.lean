module

public import HigherToposTheory.Chapter7.WielandSuccessorTuple

/-!
# Coefficients of the loop unit at a successor stage

In the tower for HTT Warning 7.2.2.31, the shifted product and the loop
product represent the same cochain. Their coefficients agree even when
lowering the degree truncates it to zero.
-/

public section

namespace HigherToposTheory.WielandTower

open WielandUnstableSquares WielandUnstableSquares.TensorResolution ClassifyingSteenrod

variable (M : UnstableModule) (s t : ℕ)

/-- Shifting the successor generators once more gives the degrees of the loop product. -/
theorem loopUnit_degrees :
    generatorDegree M (s + 1) (s + 1 + t) =
      fun i => generatorDegree M (s + 1) (s + t) i - 1 := by
  rw [Nat.succ_add s t]
  exact funext (generatorDegree_succ_shift M (s + 1) (s + t))

/-- The class representing a successor cochain has its loop coefficient at every generator. -/
theorem loopUnit_coeff
    (a : ((projectiveResolution M).P (s + 1)).Hom (positivePolynomialTensor (single (s + 1 + t))))
    (i : Σ k, (syzygy M (s + 1)).grade k) :
    (cyclicClassEquiv _ ((cyclicDetection M (s + 1) (s + 1 + t)).symm a) i).val =
      (loopCoefficientEquiv M s t a i).val := by
  rw [loopCoefficientEquiv_next, cyclicDetection, Equiv.symm_trans_apply, Equiv.apply_symm_apply]

end HigherToposTheory.WielandTower
