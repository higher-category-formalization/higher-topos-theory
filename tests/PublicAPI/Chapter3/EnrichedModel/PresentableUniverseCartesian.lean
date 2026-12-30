module

import HigherToposTheory

open HigherToposTheory.PresentableUniverseCartesian

example : List Lean.Name :=
  [``preservesLimit_toContinuousPresheaves,
    ``preservesLimitsOfShape_toContinuousPresheaves,
    ``preservesFiniteLimits_toContinuousPresheaves,
    ``preservesFiniteProducts_toContinuousPresheaves,
    ``isLocallyPresentable_continuousPresheaves,
    ``hasLimitsOfSize_continuousPresheaves,
    ``hasLimitsOfSize_small_continuousPresheaves,
    ``hasFiniteLimits_continuousPresheaves,
    ``hasFiniteProducts_continuousPresheaves,
    ``cartesianMonoidalCategory_continuousPresheaves,
    ``braidedCategory_continuousPresheaves,
    ``symmetricCategory_continuousPresheaves,
    ``EnlargedInstances.instHasFiniteLimits_continuousPresheaves,
    ``EnlargedInstances.instHasFiniteProducts_continuousPresheaves,
    ``EnlargedInstances.instCartesianMonoidalCategory_continuousPresheaves,
    ``EnlargedInstances.instBraidedCategory_continuousPresheaves,
    ``EnlargedInstances.instSymmetricCategory_continuousPresheaves,
    ``preservesLimitsOfSize_toContinuousPresheaves,
    ``monoidal_toContinuousPresheaves,
    ``monoidal_toContinuousPresheaves_unique,
    ``braided_toContinuousPresheaves,
    ``braided_toContinuousPresheaves_unique,
    ``isIso_terminalComparison_toContinuousPresheaves,
    ``isIso_prodComparison_toContinuousPresheaves,
    ``isIso_ε_toContinuousPresheaves,
    ``isIso_μ_toContinuousPresheaves,
    ``unitComparison_toContinuousPresheaves,
    ``tensorComparison_toContinuousPresheaves,
    ``tensorComparison_toContinuousPresheaves_hom_fst,
    ``tensorComparison_toContinuousPresheaves_hom_snd,
    ``tensorComparison_toContinuousPresheaves_inv_fst,
    ``tensorComparison_toContinuousPresheaves_inv_snd,
    ``lift_tensorComparison_toContinuousPresheaves_hom,
    ``map_lift_tensorComparison_toContinuousPresheaves_inv,
    ``toUnit_unitComparison_toContinuousPresheaves_hom,
    ``braiding_tensorComparison_toContinuousPresheaves_hom]
