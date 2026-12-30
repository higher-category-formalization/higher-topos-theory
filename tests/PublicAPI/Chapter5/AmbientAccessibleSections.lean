module

import HigherToposTheory

/-! Public import checks for HTT Corollary 5.4.7.17 at an ambient universe, and HTT
Proposition 5.5.3.17 and HTT Theorem 5.5.3.18 at the universe of `Pr^R`. -/

example : List Lean.Name :=
  [``HigherToposTheory.ambientAccessibleCatSubcategory,
   ``HigherToposTheory.ambientAccessibleSections,
   ``HigherToposTheory.ambientAccessibleSectionsStatement,
   ``HigherToposTheory.sectionPresentability,
   ``HigherToposTheory.prR_isClosedUnderSmallLimitDiagrams_of_presentableFibrationClassification,
   ``HigherToposTheory.prR_admitsSmallLimits_and_preservesSmallLimits_of_presentableFibrationClassification]
