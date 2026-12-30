module

import HigherToposTheory

open CategoryTheory HigherToposTheory SSet

-- PadicFiniteFixedInjective
example : List Lean.Name :=
  [``WielandProfiniteSite.inflateFiniteTopRep,
    ``WielandProfiniteSite.inflateFiniteTopRep_apply,
    ``WielandProfiniteSite.inflateFiniteDiscreteRep,
    ``WielandProfiniteSite.inflateFiniteDiscreteRepMap,
    ``WielandProfiniteSite.inflateFiniteDiscreteRepMap_apply,
    ``WielandProfiniteSite.finiteIntegralInflation,
    ``WielandProfiniteSite.finiteFixedIntegralRepMap,
    ``WielandProfiniteSite.finiteFixedIntegralRepMap_val,
    ``WielandProfiniteSite.finiteFixedIntegralRep,
    ``WielandProfiniteSite.inflatedHomToFixed,
    ``WielandProfiniteSite.inflatedHomToFixed_val,
    ``WielandProfiniteSite.fixedHomToInflated,
    ``WielandProfiniteSite.fixedHomToInflated_apply,
    ``WielandProfiniteSite.finiteIntegralInflationHomEquiv,
    ``WielandProfiniteSite.finiteIntegralInflationAdjunction,
    ``WielandProfiniteSite.finiteIntegralInflationSheaf_preservesMonomorphisms,
    ``WielandProfiniteSite.finiteIntegralSheafAdjunction,
    ``WielandProfiniteSite.injective_ordinaryFiniteRep_abelianStalk]
