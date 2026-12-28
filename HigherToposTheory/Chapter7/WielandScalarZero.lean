module

public import HigherToposTheory.Chapter7.WielandScalarBase
import all HigherToposTheory.Chapter7.SimplicialSteenrodSquares
import all HigherToposTheory.Chapter7.WielandScalarDiff
import all HigherToposTheory.Chapter7.WielandScalarExpand

/-!
# The cup-zero recurrence with both starting bits retained
-/

open CategoryTheory SSet
open scoped Simplicial

namespace HigherToposTheory.WielandTower.ShuffleWeight
open SimplicialSteenrod SimplicialEilenbergMacLane

/-- At cup index zero the two endpoint contributions equal the sum obtained
by raising one input degree and varying its starting bit. -/
public theorem recurrence_zero (p s t : ℕ) (h : s + t = p + 0) (x y : ZMod 2) :
    coeff p 0 s t h x y + coeff p 0 s t h (x + 1) (y + 1) =
      (coeff (p + 1) 0 (s + 1) t (by omega) x y +
        coeff (p + 1) 0 (s + 1) t (by omega) (x + 1) y) +
      (coeff (p + 1) 0 s (t + 1) (by omega) x y +
        coeff (p + 1) 0 s (t + 1) (by omega) x (y + 1)) := by
  rw [Nat.add_zero] at h
  subst p
  rw [← diff, cobdry_cupKFun_zero, Pi.add_apply]
  exact expand (s + t) 0 s t rfl x y

end HigherToposTheory.WielandTower.ShuffleWeight
