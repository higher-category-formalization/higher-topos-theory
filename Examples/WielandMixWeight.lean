module

import HigherToposTheory.Chapter7.WielandMixWeight

/-!
# Diagonal weights on the cyclic bar generator

In degree six the last two interior weights have opposite parity.
At the cutoff the top square survives, then truncation kills the next square.
-/

open CategoryTheory

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane SimplicialSteenrod ClassifyingSteenrod

-- At j = 10 and 11 the diagonal factors are respectively 15 and 6.
example : evalAlt (barCocycle2 6 ≫ steenrodSq 4 6) = 1 := by
  rw [mixWeight_bar 10 6 (by decide)]
  decide

example : evalAlt (barCocycle2 6 ≫ steenrodSq 5 6) = 0 := by
  rw [mixWeight_bar 11 6 (by decide)]
  decide

example (s : ℕ) : evalAlt (barCocycle2 s ≫ steenrodSq s s) = 1 := by
  have h := mixWeight_bar (2 * s) s (by omega)
  rw [show 2 * s - s = s by omega] at h
  rw [h]
  simp [mixWeight]

example (s : ℕ) : evalAlt (barCocycle2 s ≫ steenrodSq (s + 1) s) = 0 := by
  have h := mixWeight_bar (2 * s + 1) s (by omega)
  rw [show 2 * s + 1 - s = s + 1 by omega] at h
  rw [h]
  simp [mixWeight]

end HigherToposTheory.WielandTower
