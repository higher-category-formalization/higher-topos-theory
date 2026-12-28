module

public import HigherToposTheory.Chapter7.WielandStartTowerSeed

/-!
# Bounds for the input to the Wieland tower

For HTT Warning 7.2.2.31, the cyclic nullhomotopy criterion requires finite
grades and an upper degree bound. The shift raises the bound by `t`.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.StartTower

open WielandUnstableSquares WielandUnstableSquares.TensorResolution

variable {Z : SSet.{0}} (z : Z _⦋0⦌) (t : ℕ)

/-- Shifting degreewise finite pointed cohomology preserves degreewise finiteness. -/
theorem input_finite (h : ∀ n, Finite (PointH z n)) :
    ∀ k, Finite ((input z t).grade k) := by
  intro k
  change Finite ((0 + t ≤ k) → PointH z (k - (0 + t)))
  have := h (k - (0 + t))
  infer_instance

/-- Pointed cohomology vanishing above `D` gives input vanishing above `D + t`. -/
theorem input_bound {D : ℕ} (h : ∀ n, D < n → Subsingleton (PointH z n)) :
    ∀ k, D + t < k → Subsingleton ((input z t).grade k) := by
  intro k hk
  change Subsingleton ((0 + t ≤ k) → PointH z (k - (0 + t)))
  have := h (k - (0 + t)) (by omega)
  infer_instance

end HigherToposTheory.WielandTower.StartTower
