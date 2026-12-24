module

import HigherToposTheory.Chapter1.WeakExponentialInvariance

open HigherToposTheory

example : List Lean.Name :=
  [``IsExponentialSpan, ``IsExponentialEvaluation.isExponentialSpan,
   ``isExponentialSpan_iff_of_iso, ``isExponentialSpan_map_iff,
   ``exhibitsWeakExponential_iff_isExponentialSpan,
   ``exhibitsWeakExponential_iff_of_iso_localization,
   ``exhibitsWeakExponential_iff_of_localization_map_eq,
   ``exhibitsWeakExponential_iff_of_weakEquivalence,
   ``exists_evaluation_exhibitsWeakExponential, ``exists_standardWeakExponentialSpan,
   ``exhibitsWeakExponential_map_iff_of_fibrant,
   ``StandardWeakExponentialSpan.mapRightQuillen,
   ``StandardWeakExponentialSpan.exhibitsWeakExponential_map_iff]
