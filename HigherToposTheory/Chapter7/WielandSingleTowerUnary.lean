module

public import HigherToposTheory.Chapter7.WielandSingleTowerCoordinate
public import HigherToposTheory.Chapter7.WielandUnaryImage
import HigherToposTheory.Chapter7.WielandInitialKernel
import all HigherToposTheory.Chapter7.WielandResolutionTower
import all HigherToposTheory.Chapter7.WielandSingleTowerCoordinate

/-!
# Higher unary classes on the evaluated coordinate

For HTT Warning 7.2.2.31, use the identity evaluation at shift zero
to test the pullback of higher classes on the projected coordinate.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.SingleTower

open StartTower JointTower SeedKernel

/-- Generation by the fundamental class, addition, squares and cups implies
the higher vanishing needed on the chosen projection. -/
theorem higher {Z : SSet.{0}} {z : Z _⦋0⦌} (E : Evaluated z)
    (i : Σ k, (input z 0).grade k) (hi : i.2 ≠ 0)
    (hu : ∀ j : Σ k, (input z 0).grade k, j.2 ≠ 0 → j = i)
    (hn : 0 < i.1) (hgen : ∀ k, i.1 < k → ∀ a, UnaryGenerated i.1 k a) :
    ∀ k, i.1 < k → ∀ a, pointPullLinear (coordinate E i) k a = 0 := by
  have hk := (initial_kernel z (input z 0) 0 (pointedSquares_adem z) (pointedSquares_adem _)
    ⟨fun _ => LinearMap.id, fun _ _ _ => rfl⟩ E.R.q E.R.hq (pointedSquares_adem _)
    E.R.j E.R.b (fun _ => Function.bijective_id) E.R.reads E.R.over
    E.A E.reads E.coordinates).1
  exact projection_higher_zero (input z 0) (pointedSquares_adem _) E.A E.reads
    (pointedSquares_adem _) (projection E.R.stage) hk i hi hu hn hgen

end HigherToposTheory.WielandTower.SingleTower
