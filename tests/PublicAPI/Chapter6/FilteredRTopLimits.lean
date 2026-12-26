module

import HigherToposTheory

/-!
# Public API check for `HigherToposTheory.Chapter6.FilteredRTopLimits`
-/

example : List Lean.Name :=
  [ ``HigherToposTheory.FilteredRTopLimits.exists_toposFibration_iso_rTop
  , ``HigherToposTheory.FilteredRTopLimits.exists_cartesianSections_comparison
  , ``HigherToposTheory.FilteredRTopLimits.exists_toposFibration_comparison
  , ``HigherToposTheory.FilteredRTopLimits.simplicialLeftConeLeg_mem_rTop
  , ``HigherToposTheory.FilteredRTopLimits.isInfinityTopos_conePoint
  , ``HigherToposTheory.FilteredRTopLimits.range_le_rTop
  , ``HigherToposTheory.FilteredRTopLimits.comparison_mem_rTop
  , ``HigherToposTheory.FilteredRTopLimits.isClosedUnderLimitDiagramsOfShape_rTop
  , ``HigherToposTheory.FilteredRTopLimits.rTop_admitsLimit_and_preservesLimit_filteredPoset
  , ``HigherToposTheory.FilteredRTopLimits.rTop_admitsLimit_and_preservesLimit_of_op_cofinal
  , ``HigherToposTheory.FilteredRTopLimits.exists_filteredPoset_op_cofinal
  , ``HigherToposTheory.FilteredRTopLimits.rTop_admitsFilteredLimits_and_preservesFilteredLimits
  ]
