module

public import HigherToposTheory.Chapter7.WielandUnarySuspension

/-!
# The first square as a unary class

In the calculation for HTT Warning 7.2.2.31 we compare these classes
in successive generator degrees by cohomology suspension.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane

/-- The first Steenrod square of the pointed fundamental class. -/
def unaryFirstSquare (n : ℕ) : PointH (zeroVertex (ZMod 2) n) (n+1) :=
  pointSqLinear _ 1 n (pointRep _ (𝟙 (EM n)) rfl)

end HigherToposTheory.WielandTower
