module

public import HigherToposTheory.Chapter7.WielandPointGenerator
public import HigherToposTheory.Chapter7.WielandPointNatural
public import HigherToposTheory.Chapter7.WielandPointRepresentative

/-!
# The fundamental class of a single Wieland input

For the single-coordinate test in HTT Warning 7.2.2.31, pulling back the
pointed generator recovers the class of the chosen coordinate map.
-/

@[expose] public noncomputable section

open CategoryTheory SSet
open scoped Simplicial

namespace HigherToposTheory.WielandTower.SingleInput

open SimplicialEilenbergMacLane WielandUnstableSquares

/-- The class of the identity of the pointed mod-two Eilenberg–Mac Lane space. -/
def fundamental (n : ℕ) : PointH (zeroVertex (ZMod 2) n) n :=
  pointedGenerator n

/-- The fundamental class pulls back to the class represented by the coordinate. -/
theorem pointPullLinear_fundamental {X : SSet.{0}} {x : X _⦋0⦌} {n : ℕ}
    (c : PMap x (zeroVertex (ZMod 2) n)) :
    pointPullLinear c n (fundamental n) = pointRep x c.map (by
      simpa using c.map_eq_of_mem x (Subcomplex.mem_ofSimplex_obj x)) := rfl

end HigherToposTheory.WielandTower.SingleInput
