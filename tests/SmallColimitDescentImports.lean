module

import HigherToposTheory.Chapter6.SmallColimitDescent

open HigherToposTheory

example : List Lean.Name :=
  [``IsInfinityTopos.isColimitDiagram_iff_isCartesianTransformation,
    ``IsInfinityTopos.isLimitDiagram_colimitLeg,
    ``IsInfinityTopos.isLimitDiagram_coproductLeg,
    ``IsInfinityTopos.exists_isColimitDiagram_pullback,
    ``IsInfinityTopos.smallColimits_cartesianTransformations,
    ``SmallColimitDescent.universal_and_cartesianArrowPushouts_iff_descent,
    ``SmallColimitDescent.isCartesianTransformation_of_isColimitDiagram_arrow,
    ``CartesianEdgeColimits.isKappaClosed_cartesianEdges,
    ``CartesianEdgeColimits.isColimitDiagram_comp_cartesianEdges_ι,
    ``CartesianEdgeColimits.hasCartesianColimitLegs_of_pushouts]
