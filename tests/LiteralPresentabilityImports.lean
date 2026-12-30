module

import HigherToposTheory.Chapter6.LiteralPresentability

open HigherToposTheory

-- HTT 5.5.3.2, 5.5.3.7, 6.2.3.1, 6.2.3.2, 6.2.3.3
example : List Lean.Name :=
  [``PresentableFibrations.isPresentableFibration_iff_isIndAccessible,
   ``isIndAccessible_and_admitsSmallColimits_printedPresheaves,
   ``categoricalEquivalences_printedYonedaRestriction_of_isIndAccessible,
   ``isSemitopos_iff_infinityToposIsSemitopos,
   ``isSemitopos_iff_isIndAccessible,
   ``IsInfinityTopos.isSemitopos,
   ``IsInfinityTopos.isIndAccessible_and_universal_and_effective,
   ``IsSemitopos.isIndAccessible_and_universal_and_effective_simplicialOvercategory]
