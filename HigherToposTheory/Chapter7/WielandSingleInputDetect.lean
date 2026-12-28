module

public import HigherToposTheory.Chapter7.WielandSingleInputBelow
public import HigherToposTheory.Chapter7.WielandSingleInputClasses

/-!
# Detection through the degree of a single coordinate
-/

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.SingleInput

open SimplicialEilenbergMacLane

/-- If the fundamental class survives both pullbacks, then pullback along
`b` detects zero on the image of pullback along `c` through degree `n`. -/
public theorem detects {X Z : SSet.{0}} {x : X _⦋0⦌} {z : Z _⦋0⦌} {n : ℕ}
    (b : PMap z x) (c : PMap x (zeroVertex (ZMod 2) n))
    (hd : pointPullLinear b n (pointPullLinear c n (fundamental n)) ≠ 0)
    (k : ℕ) (hk : k ≤ n) (u : PointH (zeroVertex (ZMod 2) n) k)
    (hu : pointPullLinear b k (pointPullLinear c k u) = 0) :
    pointPullLinear c k u = 0 := by
  have h : u = 0 := by
    rcases hk.eq_or_lt with rfl | hlt
    · exact (dichotomy _ u).resolve_right fun e => hd (e ▸ hu)
    · exact (below _ _ hlt).elim _ _
  rw [h, map_zero]

end HigherToposTheory.WielandTower.SingleInput
