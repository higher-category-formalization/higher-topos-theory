module

import HigherToposTheory

open CategoryTheory HigherToposTheory SSet

-- Essentially small homotopy retracts
example : List Lean.Name := [
  ``EssentiallySmallInfinityCategories.isEssentiallyKappaSmall_of_homotopyRetract,
  ``EssentiallySmallInfinityCategories.isEssentiallyKappaSmall_of_retractCompositeEquivalence,
  ``EssentiallySmallInfinityCategories.isEssentiallyKappaSmall_of_retract_categoricalEquivalences]
