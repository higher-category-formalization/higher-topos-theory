module

import HigherToposTheory

-- HTT Proposition A.3.6.16 and the input of Proposition A.3.6.15 built in its proof
example : List Lean.Name :=
  [``HigherToposTheory.EnrichedModel.localizationDiagram,
    ``HigherToposTheory.EnrichedModel.chunkRestriction,
    ``HigherToposTheory.EnrichedModel.fibrantEvaluation,
    ``HigherToposTheory.EnrichedModel.tensorMap_chunkRestriction_fibrantEvaluation,
    ``HigherToposTheory.EnrichedModel.tensorMap_bifibrantChunkInclusion_fibrantEvaluation,
    ``HigherToposTheory.EnrichedModel.localizedPairEvaluation,
    ``HigherToposTheory.EnrichedModel.isExponentialSpan_chunkEvaluation,
    ``HigherToposTheory.EnrichedModel.isExponentialSpan_localizedPairEvaluation,
    ``HigherToposTheory.EnrichedModel.chunkLocalizationDiagram,
    ``HigherToposTheory.EnrichedModel.chunkModelDiagram,
    ``HigherToposTheory.EnrichedModel.IsExcellentModelCategory.isHomotopyLimit_chunkLocalizationDiagram]
