module

import HigherToposTheory

-- The evaluation on a small diagram chunk, and the bijection (★) of HTT Proposition A.3.6.16
example : List Lean.Name :=
  [``HigherToposTheory.EnrichedModel.EvaluationMap.chunkEvaluation,
    ``HigherToposTheory.EnrichedModel.EvaluationMap.compChunkEvaluation,
    ``HigherToposTheory.EnrichedModel.EvaluationMap.exists_bifibrant_diagramsIn_iso,
    ``HigherToposTheory.EnrichedModel.EvaluationMap.compChunkEvaluation_injective,
    ``HigherToposTheory.EnrichedModel.EvaluationMap.compChunkEvaluation_surjective_of_isCofibrant,
    ``HigherToposTheory.EnrichedModel.EvaluationMap.bijective_compChunkEvaluation]
