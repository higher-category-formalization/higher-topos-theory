module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Pair contributions to the second binary digit
-/

public section

namespace HigherToposTheory.WielandTower

variable {α : Type*} [LinearOrder α]

/-- Sum the products over distinct pairs, counting each pair in increasing order. -/
def pairSum (s : Finset α) (v : α → ZMod 2) : ZMod 2 :=
  ∑ j ∈ s, ∑ k ∈ s with j < k, v j * v k

end HigherToposTheory.WielandTower
