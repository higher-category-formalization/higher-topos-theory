module

public import HigherToposTheory.Chapter7.WielandSingleTowerImage
public import HigherToposTheory.Chapter7.WielandSingleTowerRead
public import HigherToposTheory.Chapter7.WielandSingleInputApplication
import all HigherToposTheory.Chapter7.WielandStartTowerCompared

/-!
# The first kernel for a single nonzero homogeneous class

In the tower for HTT Warning 7.2.2.31, detection of the projected class
comes from the given comparison. Only strictly higher operations on a
positive-degree class require a vanishing hypothesis.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.SingleTower

open StartTower JointTower SeedKernel SingleInput SimplicialEilenbergMacLane

variable {Z : SSet.{0}} {z : Z _⦋0⦌} (E : Evaluated z)

/-- The chosen evaluation satisfies the first kernel test when higher classes
pull back to zero along its unique nonzero coordinate. -/
theorem first_kernel (i : Σ k, (input z 0).grade k) (hi : i.2 ≠ 0)
    (hu : ∀ j : Σ k, (input z 0).grade k, j.2 ≠ 0 → j = i)
    (high : 0 < i.1 → ∀ k, i.1 < k → ∀ u, pointPullLinear (coordinate E i) k u = 0) :
    E.R.Kernel := by
  intro k
  rw [← E.R.project_lift]
  refine kernel_of_single (projection E.R.stage) E.R.b (coordinate E i)
    (coordinate_image E i hi hu) (detected E i hi) ?_ k
  exact vanishing_above _ high

end HigherToposTheory.WielandTower.SingleTower
