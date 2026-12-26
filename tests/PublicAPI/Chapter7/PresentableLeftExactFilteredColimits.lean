import HigherToposTheory

open HigherToposTheory HigherToposTheory.FunctorFilteredColimits

example : List Lean.Name := [
  ``IsPresentableQuasicategory.admitsFiniteLimits,
  ``isPresentableWithLeftExactFilteredColimits_iff_isIndAccessible,
  ``isPresentableWithLeftExactFilteredColimits_iff_hasLeftExactFilteredColimits,
  ``IsPresentableWithLeftExactFilteredColimits.of_localization,
  ``IsPresentableWithLeftExactFilteredColimits.essentialImageSubcategory,
  ``isPresentableQuasicategory_truncatedObjects_presheaves,
  ``IsNTopos.isPresentableWithLeftExactFilteredColimits,
  ``IsInfinityTopos.isPresentableWithLeftExactFilteredColimits]
