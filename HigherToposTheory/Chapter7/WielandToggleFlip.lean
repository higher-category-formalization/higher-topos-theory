module

public import HigherToposTheory.Chapter7.WielandToggleBase
public import HigherToposTheory.Chapter7.WielandToggleExt

/-!
# Exchanging the two inner operations on normalized generators
-/

@[expose] public section

open CategoryTheory SSet

namespace HigherToposTheory.WielandTower.FourOp.Specialize
open Exchange Permutation ShuffleWeight.Sum

/-- Swapping the output blocks toggles the outer bit and exchanges both inner degrees and bits. -/
theorem OnCuts.flip {B : Nested complex} (h : OnCuts B) : Flip B rho := by
  intro n k s t hn z x y
  apply op_ext
  intro m j β
  erw [ModuleCat.comp_apply, rho_b, ModuleCat.comp_apply, h, h, ← output_b, four_b]

end HigherToposTheory.WielandTower.FourOp.Specialize
