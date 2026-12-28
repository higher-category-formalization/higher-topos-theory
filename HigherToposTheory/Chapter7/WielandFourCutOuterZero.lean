module

public import HigherToposTheory.Chapter7.WielandFourCutInnerZero

public section

open CategoryTheory CategoryTheory.Limits SSet
open scoped Simplicial

namespace HigherToposTheory.WielandTower.FourOp.Specialize

open Permutation Primitive Exchange ShuffleBasis

/-- The nested cut vanishes on a degenerate simplex in every orientation. -/
theorem four_zero {N n : ℕ} {m : SimplexCategory} (k s t : ℕ)
    (hn : k + (s + t) = n) (z x y : ZMod 2) (β : ⦋N⦌ ⟶ m) (hb : ¬ Mono β) :
    fourCut k s t hn z x y β = 0 := by
  unfold fourCut
  refine allCuts_zero k β _ ?_ hb
  intro p q h l r bad
  rcases bad with hl | hr
  · simp only [inner_zero _ _ l hl, join_zero_left, join_zero_right, ite_self]
  · simp only [inner_zero _ _ r hr, join_zero_left, join_zero_right, ite_self]

end HigherToposTheory.WielandTower.FourOp.Specialize
