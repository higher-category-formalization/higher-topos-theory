module

public import HigherToposTheory.Chapter7.WielandWeightBase
import all HigherToposTheory.Chapter7.SimplicialSteenrodSquares

/-!
# The cup coefficient with both starting bits specified
-/

open CategoryTheory SSet
open scoped Simplicial

namespace HigherToposTheory.WielandTower.ShuffleWeight
open SimplicialSteenrod

/-- Evaluate before forgetting the two initial bits of the alternating strings. -/
@[expose] public noncomputable def coeff (p i s t : ℕ) (h : s+t = p+i) (x y : ZMod 2) : ZMod 2 :=
  cupKFun (N := p) (k := i) h (alt p s x) (alt p t y) (𝟙 ⦋p⦌)

end HigherToposTheory.WielandTower.ShuffleWeight
