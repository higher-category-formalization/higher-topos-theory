module

import HigherToposTheory

open HigherToposTheory

-- HTT Remark 5.5.2.8: localization-free Ind-object alternative proof of Proposition 5.5.2.2
example : List Lean.Name := [
  ``IndRepresentability.exists_isKappaClosed_indObjects_equivalence_of_isPresentable,
  ``IndRepresentability.locallySmallRepresentedFunctor,
  ``IndRepresentability.areHomotopic_locallySmallRepresentedFunctor_printedCovariant,
  ``IndRepresentability.preservesSmallLimits_locallySmallRepresentedFunctor,
  ``IndRepresentability.exists_representingObject_indObjects_of_preservesSmallLimits,
  ``IndRepresentability.isRepresentable_iff_preservesSmallLimits_via_ind,
  ``IndRepresentability.isRepresentable_printedCovariant_iff_preservesSmallLimits_via_ind]
