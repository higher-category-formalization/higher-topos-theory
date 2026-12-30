module

import HigherToposTheory

open HigherToposTheory.FlatModulesLiteralInd

-- HTT Example 5.4.2.3: literal Book Ind_κ equivalence, accessibility, and compact objects
example : List Lean.Name := [
  ``finiteFreeSkeletonObj,
  ``FiniteFreeSkeleton,
  ``finiteFreeSkeletonToFiniteFree,
  ``finiteFreeSkeletonToFlat,
  ``isOrdinaryIndCompletion_finiteFreeToFlat,
  ``isOrdinaryIndCompletion_finiteFreeSkeletonToFlat,
  ``homotopyCategoryIndNerveFiniteFreeEquivalence,
  ``indNerveFiniteFreeToNerveFlat,
  ``indNerveFiniteFreeToNerveFlat_isCategoricalEquivalence,
  ``indNerveFiniteFreeToNerveFlat_categoricalEquivalences,
  ``indNerveFiniteFreeToNerveFlat_vertex_iso,
  ``printedIndYonedaVertex_eq_indObjectsNerveYoneda,
  ``nonempty_homotopyCategoryIndNerveFiniteFreeEquivalence_yoneda_iso,
  ``indNerveFiniteFreeToNerveFlat_yoneda_iso,
  ``isIndKappaAccessible_nerve_flatModuleCat,
  ``isIndAccessible_nerve_flatModuleCat,
  ``isKappaCompactObject_indNerveFiniteFree_iff,
  ``isCompactObject_indNerveFiniteFree_iff,
  ``isCompactObject_nerve_flatModuleCat_iff,
  ``isCompactObject_nerve_flatModuleCat_iff_isFinitelyPresentable,
  ``firstFactorFlat_isCompactObject_nerve,
  ``exists_compact_indNerveFiniteFree_not_yoneda,
  ``exists_ring_compact_flatModule_not_free]
