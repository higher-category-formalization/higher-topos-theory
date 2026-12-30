module

import HigherToposTheory

open HigherToposTheory

-- Accessibility of reflective subcategories (input to HTT Proposition 6.5.4.4)
example : List Lean.Name :=
  [``HigherToposTheory.locallySmall_of_isFullyFaithful,
    ``HigherToposTheory.isKappaAccessibleQuasicategory_of_isQuasicategoryLeftAdjoint]
