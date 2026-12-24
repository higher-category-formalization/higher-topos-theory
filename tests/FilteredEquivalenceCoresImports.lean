module

import HigherToposTheory.Chapter5.SmallFunctorCoreColimits

/-! The original cotensor-core module also exports its ordinary filtered-core provider. -/

open HigherToposTheory

example : List Lean.Name :=
  [``exists_stage_with_specified_inverse, ``isColimit_filteredEquivalenceCoreMapCocone,
    ``colimitFilteredEquivalenceCoreComparison_ι, ``isColimit_equivalenceCoreMapCocone,
    ``colimitSmallFunctorCoreComparison_ι]
