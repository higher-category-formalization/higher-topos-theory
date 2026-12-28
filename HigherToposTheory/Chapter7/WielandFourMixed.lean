module

public import HigherToposTheory.Chapter7.WielandFourNested

/-!
# Four-face expansions of the mixed terms in the binomial comparison
-/

@[expose] public section

namespace HigherToposTheory.WielandTower.FourFace

open SimplicialEilenbergMacLane SimplicialSteenrod

/-- The two four-face expansions give both orders of the mixed cup product. -/
theorem pair_eq {n N : ℕ} {m : SimplexCategory} (u : MixPair n N) (c : Co n m) :
    pair u c = mixPairValue u c := by
  rw [pair, nested_eq, nested_eq, mixPairValue]

/-- Expand the list of odd-weight terms as a weighted sum of four-face pairs. -/
theorem weighted_sum {p q n b : ℕ} (h : p + q + b + 2 = 3 * n)
    {m : SimplexCategory} (c : Co n m) :
    ((mixWeighted h).map fun u => mixPairValue u c).sum =
      ∑ z : MixIndex p q n, mixIndexWeight z • pair (mixIndexPair h z) c := by
  simp only [pair_eq, mixWeighted_sum]

end HigherToposTheory.WielandTower.FourFace
