module

import HigherToposTheory

open HigherToposTheory

-- Finite weak equivalence models
example : List Lean.Name := [
  ``exists_originalKan_map_realizationClass,
  ``originalKan_realization_homotopic_iff,
  ``exists_originalKan_weakEquivalence_of_realization,
  ``exists_finite_originalKan_model_iff_finiteCW]
