module

import HigherToposTheory

open HigherToposTheory.EnrichedSmallObjectObstruction

example : List Lean.Name :=
  [``BooleanSquare, ``tensorComparison, ``cotensorComparison, ``tensorPreservesColimits,
    ``isLocallyPresentable, ``diagramEnrichment, ``generator, ``generators,
    ``arrowDiagram, ``arrowDiagram_zero, ``arrowDiagram_one, ``IsOriginalFactorization,
    ``factorization_composite_eq, ``rlp_of_target_ne_top, ``forced_middle_proper,
    ``forced_middle_top, ``split, ``split_ne_top, ``split_not_le_bot,
    ``tensor_generator_not_weakSaturation, ``inputHom, ``no_middle_hom,
    ``no_enrichedSmallObjectFactorization]
