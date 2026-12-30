module

import HigherToposTheory.Chapter4.WeakExponentialLimit.Recognition
import HigherToposTheory.Chapter4.WeakExponentialLimit.GeneralCoherentMateAssembly
import HigherToposTheory.Chapter4.WeakExponentialLimit.EndComparisonEquivalence
import HigherToposTheory.Chapter4.WeakExponentialLimit.ClassifierEdge
import HigherToposTheory.Chapter4.WeakExponentialLimit.EndComparisonEdgeCoskeleton
import HigherToposTheory.Chapter4.WeakExponentialLimit.EndComparisonIntervalBoundary
import HigherToposTheory.Chapter4.WeakExponentialLimit.EndComparisonTriangle
import HigherToposTheory.Chapter4.WeakExponentialLimit.EndComparisonWalkingArrowSurjective
import HigherToposTheory.Chapter4.WeakExponentialLimit.SymmetricUnitReadback
import HigherToposTheory.Chapter4.WeakExponentialLimit.OneSkeletonSymmetricUnit
import HigherToposTheory.Chapter4.WeakExponentialLimit.RelativeSymmetricUnitEdge
import HigherToposTheory.Chapter4.WeakExponentialLimit.ExponentialInterchange
import HigherToposTheory.Chapter4.WeakExponentialLimit.StationarySymmetricUnit
import HigherToposTheory.Chapter4.WeakExponentialLimit.RealizedMateEquivalence
import HigherToposTheory.Chapter4.WeakExponentialLimit.RealizedWeakExponential
import HigherToposTheory.Chapter4.WeakExponentialLimit.CoherentCartesianProduct
import HigherToposTheory.Chapter4.WeakExponentialLimit.BifibrantCartesianProduct
import HigherToposTheory.Chapter4.WeakExponentialLimit.SymmetricComparison
import HigherToposTheory.Chapter4.WeakExponentialLimit.EndViaUnstraightening

open HigherToposTheory.WeakExponentialLimit

/-- Consolidated focused public API check across the repaired localized
model-recognition baseline (`9c354ba6`) and the six placed HTT A.3.6.15 inputs:
stationary-boundary normalization (`dfda5d50`), projective classifier edge
(`a0c5cac6`), general canonical end comparison (`5b644d95`), original product
evaluation transport and diagonal test (`bd4e9225`), one-skeleton symmetric unit
(`1d8b93b0`), and stationary symmetric unit (`53a86b86`). -/
example : List Lean.Name :=
  [``HomotopicallySurjective,
    ``presentationEquivalences,
    ``ModelHypotheses.exists_recognizedQuillenPresentation,
    ``ModelHypotheses.exists_duggerPresentation,
    ``IntervalShell.normalizesRel_boundary,
    ``rightTransformationsToEnd,
    ``rightTransformationsToEnd_point_app,
    ``rightTransformationsToEnd_edgeAt,
    ``rightTransformationsToEnd_surjective,
    ``ClassifierEdge.exists_classifiedEndSectionMatchesEdge,
    ``exists_classifiedEndSectionMatchesEdge,
    ``endComparisonEquivalence,
    ``hasSimplicialHomotopyInverse_rightTransformationsToEnd,
    ``endOverDiagrams_isFinal,
    ``originalEndSectionFiber_class_eq_of_diagramEdge,
    ``originalEndSectionFiber_homotopy_of_readback,
    ``exists_generalOriginalProductTransposition,
    ``ProductAdjointFamily.realizedEndMate,
    ``DiagramEdge.component,
    ``EvaluationTransport.component_triangle,
    ``evaluationSlice_realizeCocone,
    ``ProductComparison.inverse_projections,
    ``ModelDiagram.evaluationEdge,
    ``ProductComparison.transport_evaluation,
    ``ModelDiagram.diagonalProduct,
    ``ProductComparison.diagonalTest,
    ``ProductComparison.matePoint_homEquiv,
    ``ProductComparison.diagonalEquivalences_iff,
    ``exists_unit_of_end_homotopy,
    ``exists_rightTransformation_of_end_inverse,
    ``ProductAdjointFamily.exists_symmetricUnit_of_end_surjective,
    ``ProductAdjointFamily.symmetricAdjunction_of_end_inverse,
    ``ProductAdjointFamily.exists_oneSkeleton_symmetricUnit,
    ``ProductAdjointFamily.isLimitDiagram_oppositeCocone_of_interchange,
    ``relativeEndComparison,
    ``exists_relativeEndPath,
    ``exists_stationary_readback,
    ``exists_stationary_unit,
    ``ProductAdjointFamily.exists_stationary_symmetricUnit,
    ``ProductAdjointFamily.symmetricAdjunction,
    ``ProductAdjointFamily.OpposedComparison,
    ``exists_stationary_diagramEdge,
    ``exists_stationary_classifiedEndSectionMatchesEdge,
    ``exists_diagramEquivalence_of_diagonalEquivalences,
    ``functionSpaceIsoClass_eq_of_diagonalEquivalences,
    ``isLimitDiagram_iff_of_diagonalEquivalences,
    ``isLimitDiagram_of_diagonalEquivalences,
    ``ModelDiagram.topChartOp_comp_exponentialDiagram,
    ``ModelDiagram.exponentialDiagram_isLimit_of_interchange,
    ``ProductComparison.exists_realizedMateEquivalence,
    ``ProductComparison.exists_realizedMateEquivalence_of_diagonalTest,
    ``ProductComparison.functionSpaceIsoClass_realizedZ_eq,
    ``ProductComparison.isLimitDiagram_realizedZ_iff_of_diagonalEquivalences,
    ``ProductComparison.isLimitDiagram_realizedZ_of_diagonalEquivalences,
    ``ProductComparison.isLimitDiagram_realizedZ_iff_of_diagonalTest,
    ``ProductComparison.isLimitDiagram_realizedZ_of_diagonalTest,
    ``ProductComparison.isLimitDiagram_realizedZ_of_interchange,
    ``ProductComparison.isLimitDiagram_realizedZ_of_diagonalTest_of_interchange,
    ``ProductComparison.isHomotopyLimit_zCone_of_transfer,
    ``ProductComparison.isHomotopyLimit_zCone_of_modelPresentation,
    ``realizationFunctor,
    ``realizationFunctorCompIso,
    ``bifibrantRealization_isLocalization,
    ``quillenRealization_isLocalization,
    ``LocalizedWeakExponential,
    ``ModelWeakExponential.localized_of_products,
    ``ModelWeakExponential.localized,
    ``ProductComparison.CartesianAt,
    ``ProductComparison.diagonalTest_bijective,
    ``ProductComparison.diagonalEquivalences_of_localized,
    ``CartesianMultiplication,
    ``CartesianMultiplication.of_diagonalAdjunction,
    ``CartesianMultiplication.diagramFirstProjection,
    ``CartesianMultiplication.diagramSecondProjection,
    ``CartesianMultiplication.exists_productComparison_of_diagramIsLimit,
    ``CartesianMultiplication.cartesianAt,
    ``CartesianMultiplication.isIso_comparison,
    ``CartesianMultiplication.diagonalEquivalences,
    ``exists_coherentIso_of_rightAdjoints,
    ``exists_cartesianProductInterchange_of_diagonalAdjunction,
    ``whiskerIhomUnit,
    ``whiskerIhomUnit_isUnit,
    ``isQuasicategoryLeftAdjoint_ihom,
    ``exists_cartesianProductComparison_of_diagonalAdjunction,
    ``isLimitDiagram_realizedZ_of_diagonalAdjunction,
    ``ModelWeakExponential.localized_of_rightProper,
    ``exists_cartesianProduct_modelBifibrantNerve,
    ``isHomotopyLimit_zCone_of_duggerPresentation,
    ``isHomotopyLimit_zCone_of_duggerPresentation_of_fibrantY,
    ``isHomotopyLimit_zCone_of_duggerPresentation_of_rightProper]
