module

public import HigherToposTheory.Chapter7.WielandExchangeBase

/-!
# The Klein group of translations of the four corners
-/

public section

namespace HigherToposTheory.WielandTower.Exchange

/-- Adding two steps composes their permutations of the corners. -/
theorem embed_add (v w : Walk.V) : embed (v + w) = embed v * embed w := by
  ext i
  decide +revert

/-- The zero step fixes every corner. -/
theorem embed_zero : embed 0 = 1 := by
  simp [embed]

/-- The image of corner zero determines both coordinates of a translation. -/
theorem embed_injective : Function.Injective embed := by
  intro v w h
  have recover : ∀ x y : Walk.V, embed x 0 = embed y 0 → x = y := by decide
  exact recover v w (DFunLike.congr_fun h 0)

end HigherToposTheory.WielandTower.Exchange
