module

import HigherToposTheory

/-!
# Root Public API export check for `HigherToposTheory.Chapter7.ClassicalProperBaseChangeWrappers`
-/

open HigherToposTheory.ClassicalProperBaseChangeWrappers

example : List Lean.Name :=
  [ ``unconditional_truncatedObjects_baseChange_of_isPullback_t35Space_small
  , ``unconditional_eilenbergMacLane_baseChange_of_isPullback_t35Space_small
  , ``unconditional_cohomology_baseChange_equiv_of_isPullback_t35Space_small
  , ``unconditional_homotopySheaf_inverseImage_baseChange_of_isPullback_t35Space_small
  , ``unconditional_homotopySheaf_inverseImage_baseChange
  , ``unconditional_truncatedObjects_baseChange_of_isUniversallyClosed_t35Space_small
  , ``unconditional_eilenbergMacLane_baseChange_of_isUniversallyClosed_t35Space_small
  , ``unconditional_cohomology_baseChange_equiv_of_isUniversallyClosed_t35Space_small
  , ``unconditional_homotopySheaf_inverseImage_baseChange_of_isUniversallyClosed_t35Space_small
  , ``unconditional_truncatedObjects_baseChange_of_isUniversallyClosed
  , ``unconditional_eilenbergMacLane_baseChange_of_isUniversallyClosed
  , ``unconditional_cohomology_baseChange_equiv_of_isUniversallyClosed
  , ``unconditional_homotopySheaf_inverseImage_baseChange_of_isUniversallyClosed
  , ``unconditional_pullbackSpace_truncatedObjects_baseChange
  , ``unconditional_pullbackSpace_homotopySheaf_inverseImage_baseChange
  ]
