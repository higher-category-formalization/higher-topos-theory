module

public import HigherToposTheory.Chapter7.WielandLiftBase

/-!
# Support of the prescribed shuffles
-/

public section
open CategoryTheory CategoryTheory.Limits SSet
namespace HigherToposTheory.WielandTower.ShuffleLift
open ShuffleBasis Exchange

/-- A shuffle of length `n` cannot have more than `n` horizontal steps. -/
theorem image_eq_zero (n p : ℕ) (h : n < p) : image n p = 0 := by
  rw [image_sum, Finset.powersetCard_eq_empty.mpr (by simpa using h), Finset.sum_empty]

end HigherToposTheory.WielandTower.ShuffleLift
