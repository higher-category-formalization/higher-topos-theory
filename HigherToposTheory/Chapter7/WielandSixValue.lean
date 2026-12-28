module

public import HigherToposTheory.Chapter7.WielandSixTransfer

/-!
# Values of the nested operation on normalized simplex generators
-/

public section

open CategoryTheory CategoryTheory.Limits SSet
open scoped Simplicial

namespace HigherToposTheory.WielandTower.FourOp.Specialize
open Permutation Primitive Exchange ShuffleBasis

/-- The closed degree-zero family and its positive-degree terms realize the cut prescription. -/
theorem nested_onCuts : OnCuts fourNested := by
  apply OnCuts.of_fourFamily
  intro n k s t h z x y m j
  exact congrFun (congrFun (evalCut four_closed k s t h z x y) m) j

/-- Evaluate the nested operation on the leaf of any simplex map. -/
theorem nested_eval {n j : ℕ} {m : SimplexCategory} (k s t : ℕ) (h : k + (s + t) = n)
    (z x y : ZMod 2) (β : ⦋j⦌ ⟶ m) :
    (fourNested n k s t h z x y (1 : ZMod 2)).val m j (leaf β) =
      fourCut k s t h z x y β :=
  nested_onCuts n k s t h z x y m j β

end HigherToposTheory.WielandTower.FourOp.Specialize
