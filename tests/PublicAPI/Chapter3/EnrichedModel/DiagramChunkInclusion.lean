module

import HigherToposTheory

-- DiagramChunkInclusion
example : List Lean.Name := [
  ``HigherToposTheory.EnrichedModel.bifibrantInclusion,
  ``HigherToposTheory.EnrichedModel.bifibrantInclusion_comp,
  ``HigherToposTheory.EnrichedModel.underlyingDiagram_comp_bifibrantInclusion,
  ``HigherToposTheory.EnrichedModel.smallMap_bifibrantInclusion_map_weakEquivalence,
  ``HigherToposTheory.EnrichedModel.smallMap_bifibrantInclusion_weakEquivalence,
  ``HigherToposTheory.EnrichedChunk.IsChunk.exists_cofibrantReplacement,
  ``HigherToposTheory.EnrichedChunk.IsChunk.exists_fibrantReplacement,
  ``HigherToposTheory.EnrichedModel.exists_shrinkTarget_eq,
  ``HigherToposTheory.EnrichedModel.nonempty_values_iso,
  ``HigherToposTheory.EnrichedModel.comp_bifibrantInclusion_injective,
  ``HigherToposTheory.EnrichedModel.exists_comp_bifibrantInclusion_eq,
  ``HigherToposTheory.EnrichedModel.exists_comp_bifibrantInclusion_eq_iff]
