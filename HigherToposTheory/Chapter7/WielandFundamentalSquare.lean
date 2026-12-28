module

public import HigherToposTheory.Chapter7.WielandUnaryGenerated

/-!
# The top square of the universal unary class

For HTT Warning 7.2.2.31 this is the only possible nonzero decomposable
at twice the generator degree.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane

/-- The top Steenrod square of the pointed identity class. -/
def fundamentalSquare (n : ℕ) : PointH (zeroVertex (ZMod 2) n) (n+n) :=
  pointSqLinear _ n n (pointRep (zeroVertex (ZMod 2) n) (𝟙 (EM n)) rfl)

end HigherToposTheory.WielandTower
