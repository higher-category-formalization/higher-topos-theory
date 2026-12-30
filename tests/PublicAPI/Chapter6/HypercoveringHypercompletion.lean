module

import HigherToposTheory

open CategoryTheory HigherToposTheory SSet

-- HTT Lemma 6.5.3.4: hypercoverings and hypercompletion
example : List Lean.Name := [
  ``IsPointwiseRightKan.postcomp_diagramDegreeAtMost_of_isLeftExact,
  ``IsCoskeletonUnit.postcomp_of_isLeftExact,
  ``IsHypercovering.postcomp,
  ``isHypercovering_postcomp_iff_of_isEffectiveEpimorphism_map_iff,
  ``ReflectsIsoOnMonomorphisms.isHypercovering_postcomp_iff,
  ``GeometricMorphism.isHypercovering_inverseImage_iff,
  ``IsCotopologicalLocalization.isHypercovering_map_iff,
  ``IsInfinityTopos.isHypercovering_hypercompletion_iff]
