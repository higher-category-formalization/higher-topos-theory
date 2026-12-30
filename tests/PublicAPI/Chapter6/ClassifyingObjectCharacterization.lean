module

import HigherToposTheory

open HigherToposTheory

-- Public API name-resolution checks for HTT Proposition 6.1.6.3
example : List Lean.Name :=
  [``arrowClassSlice,
    ``arrowClassFixedTargetSlice,
    ``arrowClassPullbackFiberIsoCore,
    ``arrowClassPresheaf,
    ``arrowClassPresheaf_classifies,
    ``ArrowClassPresheafRepresentedBy,
    ``ArrowClassPresheafRepresentedBy.isClassifyingObject,
    ``IsClassifyingObject.essentiallySmall_arrowClassSlice,
    ``IsClassifyingObject.preservesSmallLimits_arrowClassPresheaf,
    ``essentiallySmall_arrowClassSlice_iff_pullbackFiber,
    ``exists_geometricEquivalence_arrowClassFiber_value,
    ``essentiallySmall_arrowClassPresheaf_value_iff_fiber,
    ``essentiallySmall_arrowClassPresheaf_value_iff_slice,
    ``ArrowClassLocalityPreservesLimits,
    ``arrowTarget_isCartesianFibration_of_hasSmallUniversalColimits,
    ``preservesSmallLimits_arrowClassPresheaf_iff_of_classifies,
    ``exists_smallArrowClassPresheaf,
    ``preservesSmallLimits_of_comp_spacesValueUniverseLift,
    ``exists_classifyingObject_iff_preservesSmallLimits_and_essentiallySmall,
    ``exists_classifyingObject_iff_local_and_essentiallySmall,
    ``exists_classifyingObject_iff_rootLocal_and_essentiallySmall]
