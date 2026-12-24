module

import HigherToposTheory.Chapter1.WeakExponentials

open HigherToposTheory

example : List Lean.Name :=
  [``exponentialComparison, ``IsExponentialEvaluation,
   ``exponentialComparison_bijective_iff_of_iso, ``isExponentialEvaluation_of_cover,
   ``exists_fibrant_iso_localization, ``hasBinaryProducts_localization,
   ``ExhibitsWeakExponential, ``ExhibitsExponential,
   ``ExhibitsWeakExponential.presentsHomotopyProduct,
   ``MultiplicationPreservesHomotopyColimitsForAll,
   ``StandardWeakExponentialSpan.presentsHomotopyProduct_projection,
   ``StandardWeakExponentialSpan.exhibitsWeakExponential_iff_isWeakExponential,
   ``StandardWeakExponentialSpan.exhibitsWeakExponential_iff_mappingPullback]
