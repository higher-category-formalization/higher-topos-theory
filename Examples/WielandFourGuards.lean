module

import HigherToposTheory.Chapter7.WielandFourBase

/-!
# Instability bounds for four-face evaluations
-/

open CategoryTheory
open scoped Simplicial

namespace HigherToposTheory.WielandTower.FourFace

open SimplicialEilenbergMacLane SimplicialSteenrod

-- Each example violates just one bound, in the order tested by diagonal.
example (c : Co 2 ⦋4⦌) : diagonal 0 3 c = 0 := by
  simp [diagonal]

example (c : Co 3 ⦋5⦌) : diagonal 0 0 c = 0 := by
  simp [diagonal]

example (c : Co 2 ⦋5⦌) : diagonal 1 2 c = 0 := by
  simp [diagonal]

-- Sq³ is unstable in degree two, whichever factor contains it.
example (c : Co 2 ⦋7⦌) : pair (⟨0, 3, 0, rfl⟩ : MixPair 2 6) c = 0 := by
  simp [pair, nested]

end HigherToposTheory.WielandTower.FourFace
