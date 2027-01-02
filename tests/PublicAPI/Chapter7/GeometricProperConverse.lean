module

import HigherToposTheory

-- GeometricProperConverse (corrected HTT Remark 7.3.1.17, Hub #3240 / #6242)
example : List Lean.Name :=
  [``HigherToposTheory.GeometricProperConverse.rightAdjointOpens,
   ``HigherToposTheory.GeometricProperConverse.coe_rightAdjointOpens,
   ``HigherToposTheory.GeometricProperConverse.le_rightAdjointOpens_iff,
   ``HigherToposTheory.GeometricProperConverse.rightAdjointOpens_mono,
   ``HigherToposTheory.GeometricProperConverse.directImage_openClass,
   ``HigherToposTheory.GeometricProperConverse.nonempty_iso_sheafDirectImage_openSubterminal,
   ``HigherToposTheory.GeometricProperConverse.comap_rightAdjointOpens_of_isClosedEmbedding,
   ``HigherToposTheory.GeometricProperConverse.rightAdjointOpens_sup_comap,
   ``HigherToposTheory.GeometricProperConverse.rightAdjointOpens_iSup_of_isKappaContinuous,
   ``HigherToposTheory.GeometricProperConverse.filteredClosedImage_of_isKappaContinuous,
   ``HigherToposTheory.GeometricProperConverse.filteredClosedImage_of_isProperGeometricMorphism,
   ``HigherToposTheory.GeometricProperConverse.closedFrobenius_of_isProperGeometricMorphism,
   ``HigherToposTheory.GeometricProperConverse.isUniversallyClosed_of_isProperGeometricMorphism,
   ``HigherToposTheory.GeometricProperConverse.isProperMap_of_isProperGeometricMorphism,
   ``HigherToposTheory.GeometricProperConverse.isProperGeometricMorphism_iff_isProperMap,
   ``HigherToposTheory.GeometricProperConverse.isProperGeometricMorphism_iff_isUniversallyClosed]
