module

public import HigherToposTheory.Chapter7.WielandRestrictedSpanStep
public import HigherToposTheory.Chapter7.WielandReachJointLimit
import all HigherToposTheory.Chapter7.WielandReachJointSequence

/-!
# Iterating generation modulo the fiber restriction kernel

For HTT Warning 7.2.2.31, the span test is needed only along comparisons
reachable from the given initial comparison. The resulting links preserve
the base maps, so these maps again determine a pointed map to the limit.
-/

public section

open CategoryTheory Limits SSet Simplicial

namespace HigherToposTheory.WielandTower.RestrictedSpan

open JointTower ReachJoint WielandUnstableSquares WielandUnstableSquares.TensorResolution

variable {M : UnstableModule} {t : ℕ} {Z : SSet.{0}} {z : Z _⦋0⦌}

/-- Every comparison reachable from `U` admits a lift satisfying the span test. -/
def Continues (U : Compared M t z 0) : Prop :=
  ∀ s (V : Compared M t z s), Reach U s V → Step V

/-- Joint generation at each reachable stage suffices for the span test. -/
theorem of_canContinue {U : Compared M t z 0} (h : CanContinue U) : Continues U :=
  fun s V hV => of_local (h s V hV)

end HigherToposTheory.WielandTower.RestrictedSpan
