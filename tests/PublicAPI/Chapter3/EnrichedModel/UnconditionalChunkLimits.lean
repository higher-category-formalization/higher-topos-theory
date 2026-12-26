module

import HigherToposTheory

-- Unconditional HTT Corollary A.3.6.18 below the universe enlargement (without cofibrancy of `C_a`)
example : List Lean.Name :=
  [``HigherToposTheory.EnrichedModel.trivialFibration_eHomWhiskerRight,
    ``HigherToposTheory.EnrichedModel.weakEquivalence_eHomWhiskerRight,
    ``HigherToposTheory.EnrichedModel.restriction_pointwiseCotensor,
    ``HigherToposTheory.EnrichedModel.enrichedUnderlying_enrichedRestriction,
    ``HigherToposTheory.EnrichedModel.isIso_restrictionAdjunctionHom,
    ``HigherToposTheory.EnrichedModel.chunkRestrictionLocalization,
    ``HigherToposTheory.EnrichedModel.toEnrichedLocalization_chunkRestrictionLocalization,
    ``HigherToposTheory.EnrichedModel.enrichedLocalizationCell_chunkRestrictionLocalization,
    ``HigherToposTheory.EnrichedModel.chunkLocalizationComparison,
    ``HigherToposTheory.EnrichedModel.IsKanClosedFor,
    ``HigherToposTheory.EnrichedModel.weakEquivalence_chunkRestrictionLocalization,
    ``HigherToposTheory.EnrichedModel.KanClosedChunk,
    ``HigherToposTheory.EnrichedModel.KanClosedChunk.isChunk,
    ``HigherToposTheory.EnrichedModel.KanClosedChunk.isDiagramChunk,
    ``HigherToposTheory.EnrichedModel.KanClosedChunk.isDiagramChunk_left,
    ``HigherToposTheory.EnrichedModel.KanClosedChunk.isKanClosedFor,
    ``HigherToposTheory.EnrichedModel.KanClosedChunk.toSimultaneousChunk,
    ``HigherToposTheory.EnrichedModel.KanClosedChunk.exists_le,
    ``HigherToposTheory.EnrichedModel.KanClosedChunk.exists_mem,
    ``HigherToposTheory.EnrichedModel.isCardinalFiltered_kanClosedChunk,
    ``HigherToposTheory.EnrichedModel.IsExcellentModelCategory.localizedChunkLimits_unconditional]
