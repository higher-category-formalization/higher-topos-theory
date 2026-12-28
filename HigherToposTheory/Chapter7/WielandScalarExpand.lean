module

import all HigherToposTheory.Chapter7.WielandScalarBase
import all HigherToposTheory.Chapter7.WielandScalarAlt
import all HigherToposTheory.Chapter7.SimplicialSteenrodSquares

open CategoryTheory CategoryTheory.Limits SSet
open scoped Simplicial

namespace HigherToposTheory.WielandTower.ShuffleWeight
open SimplicialSteenrod SimplicialEilenbergMacLane

/-- Each differentiated input contributes both choices of its starting bit. -/
private theorem expand (p i s t : ℕ) (h : s + t = p + i) (x y : ZMod 2) :
    cupKFun (N := p + 1) (k := i) (by omega)
        (cobdry (alt (p + 1) s x)) (alt (p + 1) t y) (𝟙 ⦋p + 1⦌) +
      cupKFun (N := p + 1) (k := i) (by omega)
        (alt (p + 1) s x) (cobdry (alt (p + 1) t y)) (𝟙 ⦋p + 1⦌) =
    (coeff (p + 1) i (s + 1) t (by omega) x y +
      coeff (p + 1) i (s + 1) t (by omega) (x + 1) y) +
    (coeff (p + 1) i s (t + 1) (by omega) x y +
      coeff (p + 1) i s (t + 1) (by omega) x (y + 1)) := by
  rw [alt_diff, alt_diff, cupKFun_add_left, cupKFun_add_right]
  rfl

end HigherToposTheory.WielandTower.ShuffleWeight
