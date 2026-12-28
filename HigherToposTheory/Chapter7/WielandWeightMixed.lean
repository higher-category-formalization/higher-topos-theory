module

public import HigherToposTheory.Chapter7.WielandWeightBase
import all HigherToposTheory.Chapter7.WielandWeightBase
import all HigherToposTheory.Chapter7.CyclicNerveSquares
import all HigherToposTheory.Chapter7.SimplicialSteenrodSquares

open CategoryTheory CategoryTheory.Limits SSet
open scoped Simplicial

namespace HigherToposTheory.WielandTower.ShuffleWeight

open ClassifyingSteenrod SimplicialEilenbergMacLane SimplicialSteenrod

/-- Summing over both starting bits recovers the coefficient of the mixed pair indexed by `z`. -/
public theorem mixed (w : Weight) {p q n : ℕ} (z : MixIndex p q n) :
    let s := z.val.1.val
    let t := z.val.2.val
    let i := s + t - p
    (∑ x : ZMod 2, ∑ y : ZMod 2,
      cupKFun (N := p) (k := i) (Nat.add_sub_of_le z.property.2.2.1).symm
        (alt p s x) (alt p t y) (𝟙 ⦋p⦌)) = mixIndexWeight z :=
  w p _ _ _ (Nat.add_sub_of_le z.property.2.2.1).symm
    (Nat.le_of_lt_succ z.val.1.isLt) (Nat.le_of_lt_succ z.val.2.isLt)

end HigherToposTheory.WielandTower.ShuffleWeight
