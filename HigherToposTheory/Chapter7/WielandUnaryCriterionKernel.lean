module

public import HigherToposTheory.Chapter7.WielandUnaryCriterionData
import HigherToposTheory.Chapter7.WielandUnaryCriterionBinary
import HigherToposTheory.Chapter7.WielandUnaryCriterionChoose
import HigherToposTheory.Chapter7.WielandSingleGEMApplication

/-!
# The unshifted Wieland kernel criterion

For HTT Warning 7.2.2.31, the graded obstruction is sufficient once unary
generation holds in each positive degree supporting a nonzero pointed class.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.UnaryCriterion

open SeedKernel

variable {X : SSet.{0}} {x : X _⦋0⦌}

/-- The kernel condition is equivalent to concentration, including when all
pointed cohomology vanishes or only degree zero contributes. -/
theorem kernel_iff (E : Evaluated x) (hu : SupportedUnary x) :
    E.R.Kernel ↔ Concentrated x := by
  constructor
  · exact fun hk => ZeroTest.necessary E (E.kernel_iff.mp hk)
  · intro hc
    obtain ⟨d, ho, hg⟩ := choose_degree hc hu
    exact SingleGEM.kernel_degree E d ho (binary (hc.2 d)) hg

end HigherToposTheory.WielandTower.UnaryCriterion
