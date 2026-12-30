module

import HigherToposTheory.Chapter1.EnrichedDiagramModelCompatibility

open HigherToposTheory EnrichedFunctorCategory

example : List Lean.Name :=
  [``diagramEnrichedOrdinaryCategory, ``diagramEnrichedHom_ext,
   ``diagramEnrichedHomEquiv_symm_projection,
   ``diagramTensors, ``diagramCotensors,
   ``pointwiseTensor_map_transpose, ``pointwiseCotensor_map_transpose,
   ``diagramTensors_coefficientMap_component, ``diagramTensors_parameterMap_component,
   ``diagramCotensors_coefficientMap_component, ``diagramCotensors_parameterMap_component,
   ``evaluateTensorPushout, ``evaluateCotensorPullback,
   ``diagramTensors_isModelCompatible_injective, ``diagramCotensors_fibration_projective,
   ``diagramTensors_isModelCompatible_projective, ``exists_compatibleEnrichedDiagramModelStructures]
