module

import HigherToposTheory

example : List Lean.Name := [
  ``HigherToposTheory.IsKappaAccessibleByCompactObjects,
  ``HigherToposTheory.IsKappaAccessibleQuasicategory.isKappaAccessibleByCompactObjects,
  ``HigherToposTheory.IsKappaAccessibleByCompactObjects.isKappaAccessibleQuasicategory,
  ``HigherToposTheory.isKappaAccessible_tfae,
  ``HigherToposTheory.isIndKappaAccessible_iff_isKappaAccessibleByCompactObjects,
  ``HigherToposTheory.isKappaAccessibleByCompactObjects_iff_isKappaAccessibleQuasicategory]
