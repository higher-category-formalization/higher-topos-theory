module

import HigherToposTheory

open HigherToposTheory

example : List Lean.Name :=
  [``IsSLocalObject,
   ``IsSEquivalence,
   ``localObjectProperty,
   ``localObjectsSubcategory,
   ``localObjectProperty_mk,
   ``mem_localObjectsSubcategory_zero,
   ``isSLocalObject_iff_isLocal,
   ``isSEquivalence_iff_isLocalEquivalence,
   ``isSLocalObject_iff_nativePrecomposition,
   ``isSEquivalence_iff_nativePrecomposition,
   ``isSLocalObject_iff_eHomWhiskerRight,
   ``isSEquivalence_iff_eHomWhiskerRight,
   ``isSLocalObject_range_iff_localizationLeftAdjoints,
   ``sEquivalences_eq_arrowsInvertedBy,
   ``isLocalizationMorphism_localObjectProperty_iff,
   ``IsSLocalObject.of_iso,
   ``isSLocalObject_iff_of_iso,
   ``isClosedUnderIsomorphisms_localObjectProperty,
   ``isSEquivalence_of_mem,
   ``isSEquivalence_of_isEquivalenceEdge,
   ``isSEquivalence_empty_iff,
   ``isSEquivalence_twoOfThree,
   ``IsSEquivalence.of_isEdgeRetract,
   ``isSEquivalence_iff_of_homMk_eq,
   ``isEquivalenceEdge_of_isSEquivalence,
   ``isSEquivalence_iff_isEquivalenceEdge_of_isSLocalObject,
   ``IsSLocalObject.anti,
   ``localObjects_anti,
   ``IsSEquivalence.mono,
   ``sEquivalences_mono,
   ``isSLocalObject_sEquivalences_iff,
   ``localObjects_sEquivalences,
   ``isSEquivalence_sEquivalences_iff,
   ``galoisConnection_localObjects]
