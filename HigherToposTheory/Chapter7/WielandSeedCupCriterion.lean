module

public import HigherToposTheory.Chapter7.WielandSeedCupComparison
public import HigherToposTheory.Chapter7.WielandSeedCupPull
public import HigherToposTheory.Chapter7.WielandSeedCupRange

/-!
# A cup product criterion for the initial comparison

For HTT Warning 7.2.2.31, the kernel condition identifies the section image
with the range of the first projection on pointed cohomology. Conversely,
if the evaluated free classes generate under sums, squares and cup products,
cup closure puts every projected class in the section image.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.SeedCup

open WielandUnstableSquares WielandUnstableSquares.TensorResolution SeedKernel JointTower StartTower

variable {Z : SSet.{0}} {z : Z _⦋0⦌} {E : Evaluated z}

/-- The kernel condition forces closure under cup products in arbitrary degrees. -/
theorem cup_of_kernel (D : Split E) (hk : E.R.Kernel) : CupClosed D.Image :=
  cupClosed_of_range (projection E.R.stage) D.Image ((kernel_iff_image D).mp hk)

/-- Under generation on the initial product, cup closure suffices for the kernel condition. -/
theorem kernel_iff_cup (D : Split E) (hg : ∀ k a, Hull (Free E) k a) :
    E.R.Kernel ↔ CupClosed D.Image := by
  refine ⟨cup_of_kernel D, fun hc => E.kernel_iff.mpr ((generated_iff E).mpr ?_)⟩
  intro k a
  apply (image_iff D k _).mp
  exact pull_hull (projection E.R.stage) D.Image (Split.Image.zero D)
    (fun _ _ _ ha hb => ha.add hb) (fun _ _ ha i => ha.square i) hc (Free E)
    (fun l b hb => (image_iff D l _).mpr ⟨b, hb, rfl⟩) k a (hg k a)

end HigherToposTheory.WielandTower.SeedCup
