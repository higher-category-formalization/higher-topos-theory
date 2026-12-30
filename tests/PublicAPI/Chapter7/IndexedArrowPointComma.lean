module

import HigherToposTheory

open HigherToposTheory

example : List Lean.Name := [
  ``indexedArrowPointComma,
  ``indexedArrowPointCommaArrow,
  ``indexedArrowPointCommaSlice,
  ``indexedArrowPointCommaBase,
  ``indexedArrowPointCommaEval,
  ``indexedArrowPointCommaSource,
  ``indexedArrowPointCommaEval_arrowEndpoint_zero,
  ``indexedArrowPointCommaEval_arrowEndpoint_one,
  ``isRightFibration_indexedArrowPointCommaArrow,
  ``isCartesianFibration_indexedArrowPointCommaArrow,
  ``isCartesianFibration_indexedArrowPointCommaBase,
  ``isCartesianFibration_indexedArrowPointCommaBase_of_arrowTarget,
  ``isCartesianEdge_indexedArrowPointCommaBase_iff_arrowClassTarget,
  ``isCartesianEdge_indexedArrowPointCommaBase_iff_isLimitDiagram,
  ``isCartesianEdge_indexedArrowPointCommaBase_iff_isPullbackSquare,
  ``isPullbackSquare_indexedArrowPointCommaEval_of_isCartesianEdge,
  ``arrowClassConstantArrow,
  ``arrowClassConstantArrow_ι,
  ``arrowClassConstantArrow_source,
  ``indexedArrowPointCommaSection,
  ``indexedArrowPointCommaSection_arrow,
  ``indexedArrowPointCommaSection_slice,
  ``indexedArrowPointCommaSection_eval,
  ``indexedArrowPointCommaContraction,
  ``indexedArrowPointCommaContraction_slice,
  ``ι₀_indexedArrowPointCommaContraction,
  ``ι₁_indexedArrowPointCommaContraction,
  ``isCofinal_indexedArrowPointCommaSlice,
  ``sliceTautologicalCone,
  ``sliceTautologicalCone_diagram,
  ``sliceTautologicalCone_point,
  ``sliceTautologicalCone_vertex,
  ``isColimitDiagram_sliceTautologicalCone,
  ``indexedArrowPointCommaSourceCone,
  ``indexedArrowPointCommaSourceCone_diagram,
  ``indexedArrowPointCommaSourceCone_point,
  ``indexedArrowPointCommaSourceCone_vertex,
  ``isColimitDiagram_indexedArrowPointCommaSourceCone,
  ``exists_colimitDiagram_indexedArrowPointComma_source
]
