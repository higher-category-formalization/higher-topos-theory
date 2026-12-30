module

import HigherToposTheory.Chapter4.DiagramModelStructureComparison

open HigherToposTheory

example : List Lean.Name :=
  [``evaluationMap, ``enrichedNerveMap_evaluationMap,
    ``exists_projective_injective_diagramModels, ``IsProjectiveDiagramModel.bifibrantFor_obj,
    ``IsInjectiveDiagramModel.bifibrantFor_obj, ``exists_nerve_equivalence_projective_injective,
    ``categoricalEquivalences_evaluationMap_projective_iff_injective,
    ``categoricalEquivalences_comparison_projective_iff_injective,
    ``hasCofibrantReplacementsIn_of_weakEquivalence, ``hasFibrantReplacementsIn_of_weakEquivalence,
    ``chunkEvaluationMap, ``exists_nerve_equivalence_projective_injective_chunk,
    ``categoricalEquivalences_chunkEvaluationMap_projective_iff_injective]
