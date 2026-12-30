module

import HigherToposTheory.Chapter7.WielandOrbitProducts

/-! At prime two the diagonal and off-diagonal pairs of the level-one orbit
give different summands, even after pullback to the level-two orbit. -/

open CategoryTheory HigherToposTheory.WielandProfiniteSite

namespace HigherToposTheory.Examples.WielandOrbitProducts

private abbrev O₂ : WielandObj 2 := ⟨2⟩

example : (orbitPairEquiv (p := 2) (le_refl 1) O₂).symm
      (proj (by decide : 1 ≤ 2), proj (by decide : 1 ≤ 2)) =
    ⟨0, proj (by decide : 1 ≤ 2)⟩ := by
  simp [orbitPairEquiv]

example : (orbitPairEquiv (p := 2) (le_refl 1) O₂).symm
      (proj (by decide : 1 ≤ 2), homOf (by decide : 1 ≤ 2) 1) =
    ⟨1, proj (by decide : 1 ≤ 2)⟩ := by
  simp [orbitPairEquiv]

end HigherToposTheory.Examples.WielandOrbitProducts
