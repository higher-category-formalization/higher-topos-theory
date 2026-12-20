module

import HigherToposTheory.Chapter3.OrdinaryOppositeMarkedPresheaf

open HigherToposTheory HigherToposTheory.RelativeNerve

example : List Lean.Name := [
  ``MarkedSSet.unopEdge_opEdgeMap,
  ``MarkedSimplicialPresheafDiagram.component_hom,
  ``discreteHomSimplex_app,
  ``ordinaryOppositePresheaf_translate,
  ``ordinaryOppositeMarkedPresheaf,
  ``ordinaryOppositeMarkedPresheaf_presheaf,
  ``ordinaryOppositeMarkedPresheaf_value,
  ``ordinaryOppositePresheafMap,
  ``ordinaryOppositePresheafMap_component,
  ``ordinaryOppositeMarkedPresheafMap,
  ``ordinaryOppositeMarkedPresheafMap_component,
  ``ordinaryOppositeMarkedPresheafFunctor]
