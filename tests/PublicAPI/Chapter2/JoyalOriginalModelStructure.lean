module

import HigherToposTheory

open CategoryTheory HigherToposTheory SSet

-- JoyalOriginalModelStructure
example : List Lean.Name := [
  ``fibrations_eq_categoricalFibrations_of_joyalClasses,
  ``joyalClasses_eq_joyalModelCategory,
  ``weakEquivalence_iff_isCategoricalEquivalence_of_joyalClasses,
  ``isFibrant_iff_quasicategory_of_joyalClasses]
