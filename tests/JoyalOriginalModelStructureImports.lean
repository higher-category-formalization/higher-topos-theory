module

import HigherToposTheory.Chapter2.JoyalOriginalModelStructure

/-! Joyal's description of the Joyal model structure (HTT Remarks 2.2.5.9 and 2.2.5.10) is
exported by its narrow module. -/

example : List Lean.Name := [
  ``HigherToposTheory.fibrations_eq_categoricalFibrations_of_joyalClasses,
  ``HigherToposTheory.joyalClasses_eq_joyalModelCategory,
  ``HigherToposTheory.weakEquivalence_iff_isCategoricalEquivalence_of_joyalClasses,
  ``HigherToposTheory.isFibrant_iff_quasicategory_of_joyalClasses]
