module

import all HigherToposTheory.Chapter7.WielandWeightBase
import all HigherToposTheory.Chapter7.CyclicNerveSquares
import all HigherToposTheory.Chapter7.SimplicialSteenrodSquares

open CategoryTheory CategoryTheory.Limits SSet
open scoped Simplicial

namespace HigherToposTheory.WielandTower.ShuffleWeight
open ClassifyingSteenrod SimplicialSteenrod SimplicialEilenbergMacLane

variable {i p : ℕ}

private theorem color_total (g : Gaps i) : colorSum g 0 + colorSum g 1 = ∑ r, g r := by
  simpa only [colorSum, Nat.mod_two_not_eq_zero] using
    Finset.sum_filter_add_sum_filter_not Finset.univ (fun r : Fin (i+2) => r.val % 2 = 0) g

private theorem card_color (I : Finset (Fin (p+1))) (h : I.card = i+1) :
    (evenFaceSet I).card = (i+1) + colorSum (gapOfFinset I h) 0 := by
  simpa only [colorSum, Nat.even_iff] using card_evenFaceSet_eq_sum_even_gaps I h

end HigherToposTheory.WielandTower.ShuffleWeight
