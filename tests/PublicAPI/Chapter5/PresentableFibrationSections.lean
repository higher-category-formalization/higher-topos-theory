module

import HigherToposTheory

/-! Public import checks for HTT Proposition 5.5.3.17 (`PresentableFibrationSections`). -/

example : List Lean.Name :=
  [``HigherToposTheory.PresentableFibrationSections.isIndAccessible_correspondenceFiber,
   ``HigherToposTheory.PresentableFibrationSections.isAccessibleFunctor_of_isAssociatedLeft,
   ``HigherToposTheory.PresentableFibrationSections.isIndAccessible_sectionSpace_of_isPresentableFibration,
   ``HigherToposTheory.PresentableFibrationSections.isIndAccessible_sectionSpace_edge,
   ``HigherToposTheory.PresentableFibrationSections.exists_leftAdjoint_edgeRestriction_of_isPresentableFibration,
   ``HigherToposTheory.PresentableFibrationSections.proposition_5_5_3_17,
   ``HigherToposTheory.PresentableFibrationSections.isPresentableQuasicategory_sectionSpace]
