module

import HigherToposTheory.Chapter7.ConnectiveMorphismsAccessible

open HigherToposTheory

example : List Lean.Name :=
  [``isNConnective_iff_forall_natCast_le,
   ``IsInfinityTopos.isIndAccessible_connectiveArrows,
   ``IsInfinityTopos.isAccessibleFunctor_connectiveArrows_ι,
   ``IsInfinityTopos.isStableUnderSmallColimits_connectiveArrows,
   ``IsInfinityTopos.isPresentableQuasicategory_connectiveArrows]
