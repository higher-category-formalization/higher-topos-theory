module

import HigherToposTheory.Chapter1.QuillenAdjunctionLocalization

open HigherToposTheory

example : List Lean.Name := [
  ``IsQuillenAdjunction.leftDerivedInverted,
  ``IsQuillenAdjunction.leftDerivedInverted_iff_of_cofibrant,
  ``IsQuillenAdjunction.leftDerivedInverted_iff_homEquiv_symm,
  ``IsQuillenAdjunction.rightDerived_full_and_faithful,
  ``IsQuillenAdjunction.of_le_leftDerivedInverted,
  ``IsQuillenAdjunction.isEquivalence_leftDerived_of_eq_leftDerivedInverted,
  ``IsQuillenAdjunction.isFibrantMappingLocal_obj,
  ``IsQuillenAdjunction.bousfieldWeakEquivalences_leftDerivedInverted,
  ``IsQuillenAdjunction.isAccessibleSubcategory_leftDerivedInverted,
  ``exists_quillenAdjunctionLocalization]
