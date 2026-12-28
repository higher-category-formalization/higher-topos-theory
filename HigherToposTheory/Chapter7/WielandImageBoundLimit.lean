module

public import HigherToposTheory.Chapter7.WielandImageBoundLink
public import HigherToposTheory.Chapter7.WielandRestrictedSpanIteration
import all HigherToposTheory.Chapter7.WielandRestrictedSpanIteration

/-!
# Image bounds along reachable Wieland comparisons

For HTT Warning 7.2.2.31, degreewise finiteness of the target's pointed
cohomology lets us apply the image criterion at each reachable comparison.
-/

public section

open CategoryTheory Limits SSet Simplicial

namespace HigherToposTheory.WielandTower.ImageBound

open JointTower ReachJoint RestrictedSpan WielandUnstableSquares
open WielandUnstableSquares.TensorResolution ClassifyingSteenrod

variable {M : UnstableModule} {t : ℕ} {Z : SSet.{0}} {z : Z _⦋0⦌}

/-- Every comparison reachable from `U` admits a lift satisfying the image bound. -/
def BoundedContinuation (U : Compared M t z 0) : Prop :=
  ∀ s (V : Compared M t z s), Reach U s V → Bounded V

end HigherToposTheory.WielandTower.ImageBound
