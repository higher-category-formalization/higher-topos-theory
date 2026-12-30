module

import HigherToposTheory

open HigherToposTheory

-- HTT Remark 5.4.7.14: Cartesian dual of Prop. 5.4.7.11 (formal non-replete refutation and
-- unconditional corrected replete theorem via p.op and C.op).
example : List Lean.Name :=
  [``cartesianOnEdges,
    ``markedCartesianSections,
    ``markedCartesianSectionsEvaluation,
    ``markedCartesianSections_empty_eq_edgeCocartesianSections,
    ``PrintedLocallyCartesianSectionsStatement,
    ``isCartesianFibration_snd_of_quasicategory,
    ``isCartesianFibration_counterexampleProjection,
    ``isLocallyCartesianFibration_counterexampleProjection,
    ``not_doubleExponentialObj_markedCartesianSections,
    ``not_printedLocallyCartesianSectionsStatement,
    ``arrowCategoryOpIso,
    ``arrowCategoryOpIso_hom_arrowEvaluation,
    ``LimitClosedCatSubcategory.op,
    ``LimitClosedCatSubcategory.op_obj,
    ``LimitClosedCatSubcategory.op_mor,
    ``allSectionsOpIso,
    ``vertexSectionsOpIso,
    ``sectionVertexEvaluation_op_comm,
    ``edgePullbackOpIso,
    ``edgePullbackOpIso_hom_fst,
    ``edgePullbackOpIso_hom_snd,
    ``isLocallyCocartesianFibration_op_iff,
    ``sectionOfVertex_allSectionsOpIso,
    ``opEdgeMap_sectionEdge_comp_edgePullbackOpIso,
    ``isCartesianEdge_sectionEdge_iff_op,
    ``markedCartesianSectionsOpIso,
    ``markedCartesianSectionsOpIso_hom_ι,
    ``markedCartesianSectionsEvaluation_op_comm,
    ``LocallyCartesianSectionsStatement,
    ``locallyCartesianSectionsStatement]
