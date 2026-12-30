module

import HigherToposTheory

open HigherToposTheory
open HigherToposTheory.SimplicialPointwiseReverseMateObstruction

example : List Lean.Name := [
  ``simplicialCircleU,
  ``simplicialCircleU_edge,
  ``simplicialCircleU_zero_eq,
  ``simplicialCircleU_edge_zero_eq,
  ``simplicialCircleU_condition,
  ``sdZeroIsoDeltaZero,
  ``deltaZeroIsoUnit,
  ``sdDelta1VertexCard,
  ``sdCircleEvalColimit,
  ``sdCircleVertexCard,
  ``sdCircleVertexCard_map_edge,
  ``sdCircle_loop_eq_degen,
  ``eq_const_of_hom_simplicialCircleU_sd,
  ``factors_through_delta0_of_hom_simplicialCircleU_sd,
  ``subsingleton_pi1_of_isWeakHomotopyEquivalence_of_eq_const,
  ``not_subsingleton_pi1_of_homeomorph,
  ``not_subsingleton_pi1_addCircle,
  ``realizedCircleU_endpoint_zero,
  ``realizedCircleU_endpoint_one,
  ``realizedCircleIntervalChartU,
  ``realizedCircleHomeoU,
  ``not_weakEquivalence_of_hom_simplicialCircleU_sd,
  ``not_weakEquivalence_of_hom_simplicialCircle_sd,
  ``sdZeroTensorIso,
  ``sdDeltaZeroTensorIso,
  ``not_exists_sdPointwiseReverseMate_weakEquivalence,
  ``sdEx_tensorMate_weakEquivalence_simplicialCircleU,
  ``weakEquivalence_const_delta1_sd,
  ``exists_sdPointwiseReverseMate_weakEquivalence_delta1,
  ``PrintedSimplicialPointwiseReverseTensorMateStatement,
  ``PrintedSimplicialReverseTensorMateStatement.toPointwise,
  ``not_printedSimplicialPointwiseReverseTensorMateStatement
]
