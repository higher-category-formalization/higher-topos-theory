module

import HigherToposTheory.Chapter7.WielandMixIndex

/-!
# Mixed coefficients at the same cup index

For degree nine and right index two, the comparison pairs rows seven and
sixteen. Both pairs below have sum eight, so the lower binomial index is
one. The products are respectively 3 × 5 and 2 × 6 before reduction mod two.
-/

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane SimplicialSteenrod

example :
    let z : MixIndex 7 16 9 := ⟨(3, 5), by decide⟩
    let u := mixIndexPair (b := 2) (by decide) z
    u.i = 6 ∧ u.j = 4 ∧ u.k = 15 ∧ mixIndexWeight z = 1 := by
  decide

example :
    let z : MixIndex 7 16 9 := ⟨(2, 6), by decide⟩
    let u := mixIndexPair (b := 2) (by decide) z
    u.i = 7 ∧ u.j = 3 ∧ u.k = 15 ∧ mixIndexWeight z = 0 := by
  decide

end HigherToposTheory.WielandTower
