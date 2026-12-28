module

import all HigherToposTheory.Chapter7.WielandWeightBase
import all HigherToposTheory.Chapter7.WielandWeightColor
import all HigherToposTheory.Chapter7.CyclicNerveSquares
import all HigherToposTheory.Chapter7.SimplicialSteenrodSquares

open CategoryTheory CategoryTheory.Limits SSet
open scoped Simplicial

namespace HigherToposTheory.WielandTower.ShuffleWeight
open SimplicialEilenbergMacLane SimplicialSteenrod ClassifyingSteenrod

private abbrev Valid (i a b : ℕ) :=
  {g : Gaps i // interior g ∧ colorSum g 0 = a ∧ colorSum g 1 = b}

variable {i p s t : ℕ}

private theorem valid_total (g : Valid i (s-i) (t-i)) (h : s+t = p+i)
    (hs : s ≤ p) (ht : t ≤ p) : ∑ r, g.val r = p-i := by
  rw [← color_total g.val, g.property.2.1, g.property.2.2]
  omega

end HigherToposTheory.WielandTower.ShuffleWeight
