module

public import HigherToposTheory.Chapter7.WielandToggleBase
public import HigherToposTheory.Chapter7.WielandToggleExt

/-!
# Simultaneous inner flips of nested operations
-/

@[expose] public section

open CategoryTheory SSet
open scoped Simplicial

namespace HigherToposTheory.WielandTower.FourOp.Specialize
open Exchange Permutation ShuffleWeight.Sum

/-- The permutation swapping both inner pairs toggles both inner cut orientations. -/
theorem OnCuts.diagonal {B : Nested complex} (h : OnCuts B) : Diagonal B rho := by
  intro n k s t hn z x y
  apply op_ext
  intro m j β
  erw [ModuleCat.comp_apply, rho_a, ModuleCat.comp_apply, ← output_a, h, h]
  exact four_a k s t hn z x y β

end HigherToposTheory.WielandTower.FourOp.Specialize
