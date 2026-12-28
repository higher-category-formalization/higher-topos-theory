module

public import HigherToposTheory.Chapter7.WielandSeedKernelData
import HigherToposTheory.Chapter7.WielandStartTowerCompatible
import all HigherToposTheory.Chapter7.WielandResolutionTower

/-!
# Choosing an evaluated seed for the Wieland tower

For HTT Warning 7.2.2.31, restrict the universal evaluation along the kernel
inclusion to witness compatibility of the same first differential.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.SeedKernel

open WielandUnstableSquares WielandUnstableSquares.TensorResolution StartTower JointTower

/-- Every pointed target admits an unshifted seed with its universal evaluation. -/
theorem exists_evaluated {Z : SSet.{0}} (z : Z _⦋0⦌) : Nonempty (Evaluated z) := by
  obtain ⟨q, hq, j, b, reads, ⟨A, hA, coords⟩, null, over, surj, liftSurj⟩ :=
    exists_initial_evaluation z (input z 0) 0 (pointedSquares_adem z)
      (pointedSquares_adem _) ⟨fun _ => LinearMap.id, fun _ _ _ => rfl⟩
      (fun _ x => ⟨x, rfl⟩)
  have hc := StartTower.compatible (input z 0) 0 q hq
    ⟨BrownGitler.precomp (kerIn (coverMap (input z 0))) A, coords⟩
  exact ⟨⟨⟨q, hq, j, b, reads, hc, null, over, surj, liftSurj⟩, A, hA, coords⟩⟩

end HigherToposTheory.WielandTower.SeedKernel
