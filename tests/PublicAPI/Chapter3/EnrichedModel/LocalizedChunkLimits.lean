module

import HigherToposTheory

-- HTT Corollary A.3.6.18 below the universe enlargement, with steps (1) and (2) of its proof
example : List Lean.Name :=
  [``HigherToposTheory.exists_isHomotopyLimit_topCone_stable,
    ``HigherToposTheory.isHomotopyColimit_iff_of_weakEquivalence,
    ``HigherToposTheory.isHomotopyColimit_topCocone_iff,
    ``HigherToposTheory.exists_cofibrantReplacement_indexDiagram,
    ``HigherToposTheory.IndexChunk,
    ``HigherToposTheory.LocalizedChunkLimitStatement,
    ``HigherToposTheory.localizedChunkLimits_of_localizedChunkLimitStatement,
    ``HigherToposTheory.EnrichedModel.IsExcellentModelCategory.localizedChunkLimits,
    ``HigherToposTheory.EnrichedModel.chunkInclusion,
    ``HigherToposTheory.EnrichedModel.chunkInclusion_weakEquivalence,
    ``HigherToposTheory.EnrichedModel.chunkRestriction_chunkInclusion,
    ``HigherToposTheory.EnrichedModel.chunkLocalizationInclusion,
    ``HigherToposTheory.EnrichedModel.chunkLocalizationInclusion_naturality,
    ``HigherToposTheory.EnrichedModel.chunkLocalizationFunctor]
