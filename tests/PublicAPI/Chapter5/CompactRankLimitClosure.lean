module

import HigherToposTheory

open CategoryTheory HigherToposTheory SSet

-- Compact objects of a larger rank and small limits (HTT Lemma 5.4.7.5, Proposition 5.4.7.4)
example : List Lean.Name := [
  ``HigherToposTheory.isKappaCompactObject_indObjects_iff_rightMappingSpace,
  ``HigherToposTheory.IsKappaCompactObject.of_isLimitDiagram_of_isKappaAccessibleQuasicategory]
