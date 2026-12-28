module

public import HigherToposTheory.Chapter7.WielandLoopUnitClass

/-!
# The loop unit for a reindexed degree shift

In the resolution tower the next shift agrees with lowering each degree by
one. Transport the loop unit along this equality so the coefficient comparison
only needs equality of the underlying scalars, including in truncated degrees.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace HigherToposTheory.WielandTower

variable {ι : Type} (d E : ι → ℕ)

/-- The loop unit with source degrees presented by the next resolution shift. -/
def shiftLoopUnit (he : E = fun i => d i - 1) : gem E ⟶ loopFiber (gemPoint d) := by
  subst E
  exact loopUnit d

theorem shiftLoopUnit_point (he : E = fun i => d i - 1) :
    (shiftLoopUnit d E he).app _ (gemPoint E) = loopPoint (gemPoint d) := by
  subst E
  exact loopUnit_point d

/-- Matching coefficients give the same cyclic loop class after transport. -/
theorem push_shiftLoopUnit (he : E = fun i => d i - 1)
    (a : PositiveTuple E) (b : PositiveTuple (fun i => d i - 1))
    (hab : ∀ i, (a i).val = (b i).val) :
    pushClass (shiftLoopUnit d E he) (shiftLoopUnit_point d E he)
      ((cyclicClassEquiv E).symm a) = cyclicLoopClass d b := by
  subst E
  rw [show a = b from funext fun i => Subtype.ext (hab i)]
  exact push_loopUnit d b

end HigherToposTheory.WielandTower
