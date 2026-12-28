module

import HigherToposTheory.Chapter7.WielandSeedKernelChoose
import HigherToposTheory.Chapter7.WielandSumTestNull
import HigherToposTheory.Chapter7.CyclicNerveCohomology

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.SumTest

open ClassifyingSteenrod SimplicialEilenbergMacLane
open WielandUnstableSquares.TensorResolution SeedKernel StartTower JointTower

local notation "F" => generatorDegree (input b2 0) 1 0

-- The test map detects the degree-one bar class although every differential
-- coordinate pulls back to zero.
example : ∃ E : Evaluated b2,
    (∃ a, mod2CohomologyB2Equiv 1 (forgetPoint b2 1 (pointPullLinear E.R.j 1 a)) = 1) ∧
    ∀ i, pointPullLinear E.R.j (F i) (pointRep _ (E.R.q ≫ gemProjection F i)
      (congrArg ((gemProjection F i).app _) E.R.hq.point)) = 0 := by
  obtain ⟨E⟩ := exists_evaluated b2
  obtain ⟨a, ha⟩ := E.R.surj 1
    (RelativeMorphism.ofSimplex₀ (barCocycle2 1) b2 (zeroVertex (ZMod 2) 1) rfl).homotopyClass
  refine ⟨E, ⟨a, ?_⟩, (null_iff E E.R.j).mp E.R.null⟩
  rw [ha]
  exact mod2CohomologyB2Equiv_barCocycle2 1

end HigherToposTheory.WielandTower.SumTest
