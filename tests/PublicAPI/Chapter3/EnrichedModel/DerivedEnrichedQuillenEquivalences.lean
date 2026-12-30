module

import HigherToposTheory

example : List Lean.Name := [
  ``HigherToposTheory.IsMonoidalModelCategory.monoidalModelPushoutProduct,
  ``HigherToposTheory.IsMonoidalModelCategory.isCofibrant_unit',
  ``HigherToposTheory.IsMonoidalModelCategory.preservesInitial_tensorLeft,
  ``HigherToposTheory.IsMonoidalModelCategory.preservesInitial_tensorRight,
  ``HigherToposTheory.EnrichedModel.quillenEquivalence_iff_isEnrichedWeakEquivalence_derived,
  ``HigherToposTheory.EnrichedModel.quillenEquivalence_iff_isEquivalence_derived]
