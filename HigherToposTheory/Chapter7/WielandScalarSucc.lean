module

public import HigherToposTheory.Chapter7.WielandScalarBase
import all HigherToposTheory.Chapter7.SimplicialSteenrodSquares
import all HigherToposTheory.Chapter7.WielandScalarDiff
import all HigherToposTheory.Chapter7.WielandScalarExpand

/-!
# The alternating coefficient recurrence for positive cup indices
-/

open CategoryTheory CategoryTheory.Limits SSet
open scoped Simplicial

namespace HigherToposTheory.WielandTower.ShuffleWeight
open SimplicialSteenrod SimplicialEilenbergMacLane

/-- The two endpoint values of a positive cup split into four input terms and the two
lower cups, with the starting bits exchanged in the reversed product. -/
public theorem recurrence_succ (p i s t : ℕ) (h : s + t = p + (i + 1)) (x y : ZMod 2) :
    coeff p (i + 1) s t h x y + coeff p (i + 1) s t h (x + 1) (y + 1) =
      (coeff (p + 1) (i + 1) (s + 1) t (by omega) x y +
        coeff (p + 1) (i + 1) (s + 1) t (by omega) (x + 1) y) +
      (coeff (p + 1) (i + 1) s (t + 1) (by omega) x y +
        coeff (p + 1) (i + 1) s (t + 1) (by omega) x (y + 1)) +
      coeff (p + 1) i s t (by omega) x y + coeff (p + 1) i t s (by omega) y x := by
  rw [← diff p (i + 1) s t h x y, cobdry_cupKFun_succ, Pi.add_apply, Pi.add_apply,
    Pi.add_apply, expand p (i + 1) s t h x y]
  rfl

end HigherToposTheory.WielandTower.ShuffleWeight
