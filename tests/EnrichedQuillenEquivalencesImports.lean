module

import HigherToposTheory

open HigherToposTheory HigherToposTheory.EnrichedModel

example : List Lean.Name :=
  [``EnrichedCotensors.counit_cotensorBifunctor_map,
    ``isEnrichedModelCategory_iff_cotensorPullbackComparison,
    ``IsEnrichedModelCategory.modelTensors, ``IsSimplicialModelCategory.kanComplex_eHom,
    ``IsSimplicialModelCategory.componentsEquivHom_vertex, ``EnrichedTensors.tensorMate,
    ``EnrichedTensors.tensorMate_weakEquivalence, ``IsQuillenAdjunction.bifibrantRestriction,
    ``nonempty_iso_toChangedEnrichment_iff, ``quillenEquivalence_iff_isEnrichedWeakEquivalence,
    ``quillenEquivalence_iff_enrichedWeakEquivalences,
    ``quillenEquivalence_iff_isEnrichedWeakEquivalence_simplicial]
