module

public import HigherToposTheory.Chapter7.WielandToggleCuts
public import HigherToposTheory.Chapter7.WielandWeightedExtension

/-!
# Operations specified on normalized simplex generators
-/

@[expose] public section

open CategoryTheory SSet
open scoped Simplicial

namespace HigherToposTheory.WielandTower.FourOp.Specialize
open Exchange Permutation ShuffleWeight.Sum

/-- Evaluation of a nested operation on each generator at every simplex. -/
def OnCuts (B : Nested complex) : Prop :=
  ∀ n k s t h z x y (m : SimplexCategory) (j : ℕ) (β : ⦋j⦌ ⟶ m),
    ((B n k s t h z x y) (1 : ZMod 2)).val m j (leaf β) =
      fourCut k s t h z x y β

end HigherToposTheory.WielandTower.FourOp.Specialize
