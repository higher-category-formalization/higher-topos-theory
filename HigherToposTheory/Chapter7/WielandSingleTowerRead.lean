module

public import HigherToposTheory.Chapter7.WielandSingleTowerCoordinate
import HigherToposTheory.Chapter7.WielandStartTowerCoordinates

/-!
# Reading a coordinate along the strict lift

For HTT Warning 7.2.2.31, the fundamental class of each unshifted coordinate
pulls back along the first fiber comparison to its indexing class.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.SingleTower

open WielandUnstableSquares WielandUnstableSquares.TensorResolution
open StartTower JointTower SeedKernel SimplicialEilenbergMacLane

variable {Z : SSet.{0}} {z : Z _⦋0⦌} (E : Evaluated z) (i : Σ k, (input z 0).grade k)

/-- Reading the projected coordinate after the strict lift recovers its index. -/
theorem coordinate_read :
    pointPullLinear E.R.b i.1 (pointPullLinear (coordinate E i) i.1
      (pointRep (zeroVertex (ZMod 2) i.1) (𝟙 _) rfl)) = i.2 (by omega) := by
  refine Eq.trans ?_ (E.R.lift_coordinate i (by omega))
  apply congrArg RelativeMorphism.homotopyClass
  apply RelativeMorphism.ext
  change E.R.b.map ≫ (coordinate E i).map ≫ 𝟙 _ = _
  rw [Category.comp_id, coordinate_map]
  rfl

/-- The strict lift detects every coordinate indexed by a nonzero class. -/
theorem detected (hi : i.2 ≠ 0) :
    pointPullLinear E.R.b i.1 (pointPullLinear (coordinate E i) i.1
      (pointRep (zeroVertex (ZMod 2) i.1) (𝟙 _) rfl)) ≠ 0 := by
  rw [coordinate_read]
  intro h
  exact hi (funext fun _ => h)

end HigherToposTheory.WielandTower.SingleTower
