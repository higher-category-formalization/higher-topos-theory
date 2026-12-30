module

import HigherToposTheory

open HigherToposTheory

-- Complete proof of HTT Proposition 6.3.6.4 (étale & algebraic geometric morphisms, filtered limits)
example : List Lean.Name :=
  [``isOrthogonal_of_isLimitDiagram_right_of_eval,
    ``constantArrowFunctor,
    ``constantArrowFunctor_arrowEndpoint,
    ``isQuasicategoryLeftAdjoint_arrowEndpoint_one_constantArrowFunctor,
    ``isQuasicategoryLeftAdjoint_constantArrowFunctor_arrowEndpoint_zero,
    ``isLimitDiagram_arrowEndpoint_zero,
    ``isLimitDiagram_arrowEndpoint_one_of_exists_isInitial,
    ``ProperGeometricMorphisms.trivialToposRTopVertex,
    ``ProperGeometricMorphisms.isInitial_trivialToposRTopVertex,
    ``ProperGeometricMorphisms.rTopAlgebraicEdges,
    ``ProperGeometricMorphisms.rTopFullyFaithfulInverseImageEdges,
    ``ProperGeometricMorphisms.mem_rTopAlgebraicEdges_iff,
    ``ProperGeometricMorphisms.mem_rTopFullyFaithfulInverseImageEdges_iff,
    ``ProperGeometricMorphisms.geometricMorphismEdge_mem_rTopAlgebraicEdges_iff,
    ``ProperGeometricMorphisms.geometricMorphismEdge_mem_rTopFullyFaithfulInverseImageEdges_iff,
    ``ProperGeometricMorphisms.mem_rTopAlgebraicEdges_of_mem_rTopEt,
    ``ProperGeometricMorphisms.isMonomorphism_edgeOp_of_mem_rTopFullyFaithfulInverseImageEdges,
    ``ProperGeometricMorphisms.isOrthogonal_of_mem_rTopFullyFaithfulInverseImageEdges_of_mem_rTopAlgebraicEdges,
    ``ProperGeometricMorphisms.rTopAlgebraicEdges_eq_rightOrthogonal,
    ``ProperGeometricMorphisms.mem_rTopAlgebraicEdges_of_isLimitDiagram,
    ``ProperGeometricMorphisms.mem_rTopAlgebraicEdges_of_isFiltered_isLimitDiagram,
    ``ProperGeometricMorphisms.isAlgebraic_of_isLimitDiagram,
    ``ProperGeometricMorphisms.proposition_6_3_6_4]
