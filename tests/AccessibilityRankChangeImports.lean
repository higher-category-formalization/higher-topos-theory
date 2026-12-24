module

import HigherToposTheory

open HigherToposTheory

example : List Lean.Name :=
  [``exists_boundedSimplicialShape, ``exists_compactStageDiagram,
   ``CompactStageColimits.ofHasColimits, ``CompactStageColimits.exists_iso_apex,
   ``CompactStageColimits.exists_small_core,
   ``HasSmallFixedVertexSimplices.small_rightMappingSpace,
   ``exists_small_retraction_representatives,
   ``exists_sharpRankStageColimit, ``exists_sharpRankCompactPresentation,
   ``IsKappaAccessibleQuasicategoryOfInd.exists_small_rightMappingSpace,
   ``IsKappaAccessibleQuasicategoryOfInd.sharpRank_compactModel_and_generates,
   ``IsKappaAccessibleQuasicategoryOfInd.of_sharpRank,
   ``IsKappaAccessibleQuasicategoryOfInd.of_sharpRank_of_small,
   ``exists_indEquivalence_of_sharpRank_of_ulift]
