module

import HigherToposTheory.Chapter7.OrdinaryNerveFilteredColimits

open HigherToposTheory HigherToposTheory.FunctorFilteredColimits

example : List Lean.Name :=
  [``areHomotopic_colimitFunctorFromSection_comp,
   ``areHomotopic_nerveMap_colim,
   ``admitsFiniteColimits_nerve,
   ``admitsFiniteColimits_op_nerve,
   ``isLeftExact_colimitFunctorFromSection_nerve_iff,
   ``filteredColimitsAreLeftExact_nerve_iff_AB5OfSize,
   ``filteredColimitsAreLeftExact_nerve_largeCategory_iff_AB5OfSize]
