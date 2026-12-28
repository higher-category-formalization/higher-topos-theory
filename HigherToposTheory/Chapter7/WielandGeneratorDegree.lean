module

public import HigherToposTheory.Chapter7.WielandResolutionTower
import all HigherToposTheory.Chapter7.WielandResolutionTower

/-!
# Shifted generator degrees in the Wieland tower

For HTT Warning 7.2.2.31, the free resolution indexes generators by vectors
in the graded syzygies. These rules let the tuple and loop comparisons
compute their degrees while retaining distinct generators in the same grade.
-/

public section

namespace HigherToposTheory.WielandTower

open WielandUnstableSquares WielandUnstableSquares.TensorResolution

variable (M : UnstableModule) (s t : ℕ)

/-- The tower shifts a generator down by the specified number of degrees. -/
theorem generatorDegree_apply (i : Σ k, (syzygy M s).grade k) :
    generatorDegree M s t i = i.1 - t := by
  unfold generatorDegree
  rfl

/-- Rewrite the entire degree family when transporting a dependent tuple. -/
theorem generatorDegree_eq :
    generatorDegree M s t = fun i => i.1 - t :=
  funext (generatorDegree_apply M s t)

/-- Pointedness forces the coordinates at and below the shift to vanish. -/
theorem generatorDegree_zero_iff (i : Σ k, (syzygy M s).grade k) :
    generatorDegree M s t i = 0 ↔ i.1 ≤ t := by
  rw [generatorDegree_apply, Nat.sub_eq_zero_iff_le]

/-- Increasing the shift by one lowers the previous degree by one, truncated at zero. -/
theorem generatorDegree_succ_shift (i : Σ k, (syzygy M s).grade k) :
    generatorDegree M s (t + 1) i = generatorDegree M s t i - 1 := by
  rw [generatorDegree_apply, generatorDegree_apply, Nat.sub_sub]

end HigherToposTheory.WielandTower
