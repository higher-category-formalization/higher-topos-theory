module

import HigherToposTheory

open CategoryTheory HigherToposTheory SSet

-- PadicAbelianSheaves
example : List Lean.Name :=
  [``WielandProfiniteSite.discreteIntegralRepProperty,
    ``WielandProfiniteSite.DiscreteIntegralRep,
    ``WielandProfiniteSite.discreteIntegralUnderlyingSet,
    ``WielandProfiniteSite.discreteIntegralToContinuousSet,
    ``WielandProfiniteSite.kernelFixedEquivFixedPoints,
    ``WielandProfiniteSite.discreteIntegralAbelianPresheaf,
    ``WielandProfiniteSite.discreteIntegralAbelianPresheaf_map_val,
    ``WielandProfiniteSite.discreteIntegralAbelianPresheafForgetIso,
    ``WielandProfiniteSite.isSheaf_discreteIntegralAbelianPresheaf,
    ``WielandProfiniteSite.discreteIntegralAbelianPresheafMap,
    ``WielandProfiniteSite.discreteIntegralToAbelianSheaf,
    ``WielandProfiniteSite.discreteIntegralToAbelianSheaf_map_val,
    ``WielandProfiniteSite.discreteIntegralAbelianSheafForgetIso,
    ``WielandProfiniteSite.exists_mem_kernelFixedSubmodule,
    ``WielandProfiniteSite.discreteIntegralToAbelianSheaf_faithful,
    ``WielandProfiniteSite.discreteIntegralToAbelianSheaf_full]
