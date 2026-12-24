module

import HigherToposTheory.Chapter6.UndercategoryAccessibility

open HigherToposTheory

-- HTT Lemma 5.4.5.13, Proposition 5.4.5.15 and Corollary 5.4.5.16
example : List Lean.Name :=
  [``HasSmallKappaFilteredColimits.of_isLeftFibration,
   ``isKappaCompactObject_fatUndercategory,
   ``exists_edge_from_stage_fatUndercategory,
   ``isKappaCompactObject_simplicialUndercategory,
   ``isKappaCompactObject_simplicialUndercategory_iff,
   ``isLocallySmallQuasicategory_simplicialUndercategory,
   ``isKappaAccessibleQuasicategory_simplicialUndercategory,
   ``IsKappaAccessibleQuasicategory.simplicialUndercategory,
   ``IsKappaAccessibleQuasicategory.simplicialUndercategory_of_hasSharpCardinalBound,
   ``IsAccessibleQuasicategory.simplicialUndercategory,
   ``IsKappaAccessibleQuasicategory.fatUndercategory,
   ``IsAccessibleQuasicategory.fatUndercategory]
