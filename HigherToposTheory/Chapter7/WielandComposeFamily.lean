module

public import HigherToposTheory.Chapter7.WielandComposeGenerators
public import HigherToposTheory.Chapter7.WielandComposeBinary
public import HigherToposTheory.Chapter7.WielandComposeTensor

/-!
# Factor the four-output family into three oriented binary operations
-/

public section
open CategoryTheory CategoryTheory.Limits SSet MonoidalCategory
open scoped Simplicial
namespace HigherToposTheory.WielandTower.FourOp.Specialize
open Permutation Primitive Exchange ShuffleBasis

variable {m : SimplexCategory} {N n : ℕ}

theorem tensorRaise_innerCut (k s t : ℕ) (hn : k + (s+t) = n) (z x y : ZMod 2)
    (β : ⦋N⦌ ⟶ m) :
    tensorRaise (innerFamily s x m) (innerFamily t y m)
      (show N+k+(s+t) = n+N by omega) (innerCut k z β) = fourCut k s t hn z x y β :=
  comp_fourCut k s t hn z x y β (innerFamily s x m) (innerFamily t y m) _
    (fun _ => innerFamily_leaf s x) (fun _ => innerFamily_leaf t y)
    (fun _ _ h u v => tensorRaise_joinCut _ _ _ h u v)

theorem innerFamily_tensorRaise (k s t : ℕ) (hn : k + (s+t) = n) (z x y : ZMod 2)
    (m : SimplexCategory) (N : ℕ) :
    innerFamily k z m N ≫ tensorRaise (innerFamily s x m) (innerFamily t y m)
      (show N+k+(s+t) = n+N by omega) = fourFamily k s t hn z x y m N :=
  comp_fourFamily k s t hn z x y _ (innerFamily_leaf k z)
    (innerFamily s x m) (innerFamily t y m) _
    (fun _ => innerFamily_leaf s x) (fun _ => innerFamily_leaf t y)
    (fun _ _ h u v => tensorRaise_joinCut _ _ _ h u v)

end HigherToposTheory.WielandTower.FourOp.Specialize
