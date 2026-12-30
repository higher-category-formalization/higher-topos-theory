module

import HigherToposTheory

/-! Public root import regression test for `FlatModuleIndCompletion` (HTT Example 5.4.2.3). -/

open CategoryTheory HigherToposTheory.FlatModuleIndCompletion

example : List Lean.Name := [
  ``BalancedTensor,
  ``BalancedTensor.tmul,
  ``BalancedTensor.lift,
  ``BalancedTensor.rTensor,
  ``BalancedTensor.lTensor,
  ``BalancedTensor.rTensor_exact,
  ``IsFlatModule,
  ``IsTrivialLeftRelation,
  ``ZeroFactor,
  ``isFlatModule_tfae,
  ``isFlatModule_iff_trivialRelation,
  ``isFlatModule_iff_zeroFactor,
  ``isFlatModule_iff_isFiltered_comma,
  ``IsFlatModule.rTensor_injective,
  ``IsFlatModule.rTensor_exact,
  ``isFlatModule_iff_moduleFlat,
  ``isFlatModule_of_free,
  ``isFlatModule_of_projective,
  ``isFlatModule_of_filteredColimit,
  ``FiniteFreeModuleCat,
  ``FlatModuleCat,
  ``finiteFreeToFlat,
  ``isFlat_eq_moduleFlat,
  ``flatModuleIndEquivalence,
  ``flatModuleIndCompInclusion,
  ``flatModuleIndOnGenerators,
  ``isFinitelyPresentable_flatModuleCat_iff_retract_finiteFree,
  ``isFinitelyPresentable_flatModuleCat_iff,
  ``isFinitelyPresentable_indFiniteFree_iff,
  ``firstFactorSubmodule,
  ``firstFactorFlat,
  ``firstFactorFlat_isFinitelyPresentable,
  ``firstFactor_not_free,
  ``firstFactorFlat_not_mem_essImage_finiteFree,
  ``exists_compact_flatModule_not_free]
