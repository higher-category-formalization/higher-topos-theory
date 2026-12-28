module

public import HigherToposTheory.Chapter7.WielandStartTowerSeed
import HigherToposTheory.Chapter7.WielandStartTowerCompatible
import all HigherToposTheory.Chapter7.WielandResolutionTower

/-!
# Choosing the initial comparison for the Wieland tower

The identity on shifted pointed cohomology supplies the surjective module
map needed to realize the generators and lift the comparison to the fiber.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.StartTower

open WielandUnstableSquares WielandUnstableSquares.TensorResolution

/-- Every pointed target admits a compatible initial comparison at any shift. -/
theorem exists_seed {Z : SSet.{0}} (z : Z _⦋0⦌) (t : ℕ) : Nonempty (Seed z t) := by
  obtain ⟨q, hq, j, b, reads, lift, null, over, surj, liftSurj⟩ :=
    exists_initial_comparison z (input z t) (0 + t) (pointedSquares_adem z)
      (pointedSquares_adem _) ⟨fun _ => LinearMap.id, fun _ _ _ => rfl⟩
      (fun _ x => ⟨x, rfl⟩)
  exact ⟨⟨q, hq, j, b, reads, compatible (input z t) t q hq lift, null, over, surj, liftSurj⟩⟩

end HigherToposTheory.WielandTower.StartTower
