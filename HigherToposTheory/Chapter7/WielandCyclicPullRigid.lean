module

public import HigherToposTheory.Chapter7.WielandCyclicCoefficient
public import HigherToposTheory.Chapter7.WielandPointRepresentative

/-!
# Rigidity of pointed cyclic cocycles

For the Sullivan argument in HTT Warning 7.2.2.31, forgetting the basepoint
recovers the alternating coefficient, which determines the actual map.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.CyclicPull

open ClassifyingSteenrod SimplicialEilenbergMacLane

/-- A pointed cocycle on the cyclic nerve representing zero is strictly zero in every degree. -/
theorem strict_zero {n : ℕ} (f : B2 ⟶ EM n) (hf : f.app _ b2 = zeroVertex (ZMod 2) n)
    (h : pointRep b2 f hf = 0) : f = emZero n := by
  apply eq_of_cyclicCoefficient_eq (hf := hf) (hg := rfl)
  exact Subtype.ext (congrArg (fun a => mod2CohomologyB2Equiv n (forgetPoint b2 n a)) h)

end HigherToposTheory.WielandTower.CyclicPull
