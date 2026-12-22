module

import HigherToposTheory.Chapter1.BousfieldLocalizationExistence
import HigherToposTheory.Chapter1.SimplicialSetSelfTensor

open HigherToposTheory

example : List Lean.Name := [
  ``cofibrations_inf_bousfieldWeakEquivalences_eq_llp,
  ``isWeaklySaturated_cofibrations_inf_bousfieldWeakEquivalences,
  ``isStableUnderCobaseChangeAgainst_bousfieldWeakEquivalences,
  ``cofibrations_inf_bousfieldWeakEquivalences_pushoutProduct,
  ``weakEquivalence_of_bousfieldWeakEquivalences,
  ``rlp_cofibrations_inf_bousfieldWeakEquivalences_iff,
  ``isAccessibleSubcategory_bousfieldWeakEquivalences,
  ``exists_bousfieldLocalization_of_accessible,
  ``exists_bousfieldLocalization,
  ``simplicialSetTensorCotensor,
  ``simplicialSetTensorCotensor_isModelCompatible]
