module

public import HigherToposTheory.Chapter7.WielandBasisBase

/-!
# Alternating shuffles as sums of permutation words
-/

public section
open CategoryTheory SSet
namespace HigherToposTheory.WielandTower.ShuffleBasis
open Exchange

/-- Each choice of horizontal steps contributes its embedded word to the shuffle. -/
theorem image_sum (n p : ℕ) :
    image n p = ∑ A ∈ (Finset.univ : Finset (Fin n)).powersetCard p, gen (word A) := by
  unfold image Walk.shuffle
  rw [Preadditive.sum_comp]
  apply Finset.sum_congr rfl
  intro A _
  unfold Walk.gen
  rw [ι_normalizedChainComplexMap_f]
  rfl

end HigherToposTheory.WielandTower.ShuffleBasis
