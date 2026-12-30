module

import HigherToposTheory

open HigherToposTheory.AccessibleSubcategoryLimits

example : List Lean.Name := [
  ``accessibleSubcategory_satisfiesHomotopyPullbackLimitCriterion,
  ``accessibleSubcategory_admitsSmallLimitsOfSize,
  ``accessibleSubcategory_preservesSmallLimitsOfSize_ι,
  ``accessibleSubcategory_isClosedUnderSmallLimitDiagrams,
  ``accessibleSubcategory_remark_5_4_7_13]
