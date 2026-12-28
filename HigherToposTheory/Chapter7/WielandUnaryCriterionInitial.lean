module

public import HigherToposTheory.Chapter7.WielandUnaryCriterionKernel
public import HigherToposTheory.Chapter7.WielandSeedKernelStage

/-!
# The initial Wieland comparison under unary generation

For HTT Warning 7.2.2.31, concentration gives the kernel condition for
the chosen evaluated seed, so the comparison retains its stage and base map.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.UnaryCriterion

open SeedKernel StartTower JointTower

variable {X : SSet.{0}} {x : X _⦋0⦌}

/-- Start the comparison tower with the given seed under supported unary generation. -/
theorem initial (E : Evaluated x) (hu : SupportedUnary x) (hc : Concentrated x) :
    ∃ U : Compared (input x 0) 0 x 0, U.A = E.R.stage ∧ HEq U.base E.R.j := by
  have hk := (kernel_iff E hu).mpr hc
  exact ⟨compared E.R hk, compared_stage E.R hk, heq_of_eq (compared_base E.R hk)⟩

end HigherToposTheory.WielandTower.UnaryCriterion
