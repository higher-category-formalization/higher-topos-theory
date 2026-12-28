module

import HigherToposTheory.Chapter7.WielandOddCoefficient

namespace HigherToposTheory.WielandTower

example : ((7 : ℕ).choose 5 : ZMod 2) = 1 :=
  (odd_choose 7 2).trans (by decide)

example : ((6 : ℕ).choose 3 : ZMod 2) = 0 :=
  (odd_choose 6 1).trans (by decide)

-- The even lower index already exceeds the upper index.
example : ((3 : ℕ).choose 5 : ZMod 2) = 0 :=
  (odd_choose 3 2).trans (by decide)

-- At the last index j = a / 2 the preceding coefficient is one, but the multiplier is even.
example : ((2 : ℕ).choose 1 : ZMod 2) = 0 :=
  (odd_coefficient (a := 4) (b := 5) (j := 2) (by decide) (by decide) (by decide)).trans
    (by decide)

-- At j = 1 both factors are odd for b = 9.
example : ((7 : ℕ).choose 3 : ZMod 2) = 1 :=
  (odd_coefficient (a := 4) (b := 9) (j := 1) (by decide) (by decide) (by decide)).trans
    (by decide)

-- With b = 7 the multiplier stays odd, but the preceding coefficient is 5 choose 2.
example : ((5 : ℕ).choose 3 : ZMod 2) = 0 :=
  (odd_coefficient (a := 4) (b := 7) (j := 1) (by decide) (by decide) (by decide)).trans
    (by decide)

end HigherToposTheory.WielandTower
