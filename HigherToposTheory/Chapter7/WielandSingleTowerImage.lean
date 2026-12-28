module

public import HigherToposTheory.Chapter7.WielandSingleTowerCoordinate
import HigherToposTheory.Chapter7.WielandProjectionSupport
import HigherToposTheory.Chapter7.WielandInitialKernel
import all HigherToposTheory.Chapter7.WielandResolutionTower

/-!
# The image of the first projection for a single nonzero class

For HTT Warning 7.2.2.31, the evaluated seed detects the relations among
the projected free classes. Thus one nonzero generator suffices to recover
the full pullback image, before imposing the generation condition.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.SingleTower

open WielandUnstableSquares WielandUnstableSquares.TensorResolution
open StartTower JointTower SeedKernel

/-- The unique nonzero homogeneous class indexes a coordinate whose pullback
has the same image as the first fiber projection in every degree. -/
theorem coordinate_image {Z : SSet.{0}} {z : Z _⦋0⦌} (E : Evaluated z)
    (i : Σ k, (input z 0).grade k) (hi : i.2 ≠ 0)
    (hu : ∀ j : Σ k, (input z 0).grade k, j.2 ≠ 0 → j = i) :
    ∀ n, LinearMap.range (pointPullLinear (projection E.R.stage) n) =
      LinearMap.range (pointPullLinear (coordinate E i) n) :=
  projection_single (input z 0) (pointedSquares_adem _) E.A E.reads (pointedSquares_adem _)
    (projection E.R.stage)
    (initial_kernel z (input z 0) 0 (pointedSquares_adem z) (pointedSquares_adem _)
      ⟨fun _ => LinearMap.id, fun _ _ _ => rfl⟩ E.R.q E.R.hq (pointedSquares_adem _)
      E.R.j E.R.b (fun _ => Function.bijective_id) E.R.reads E.R.over
      E.A E.reads E.coordinates).1 i hi hu

end HigherToposTheory.WielandTower.SingleTower
