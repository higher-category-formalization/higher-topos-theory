module

import HigherToposTheory

-- CartesianClassifierLimitSections (HTT 3.3.3.2)
example : List Lean.Name :=
  [``HigherToposTheory.MarkedSSet.categoricalEquivalences_markedMapOverPostcomp,
    ``HigherToposTheory.MarkedSSet.markedMapOverPointIso,
    ``HigherToposTheory.cartesianFibrationClassifiedBy_cartesianClassifierPullback,
    ``HigherToposTheory.cartesianClassifierPullbackRestrictionIso,
    ``HigherToposTheory.exists_categoricalEquivalence_limit_cartesianSections,
    ``HigherToposTheory.exists_categoricalEquivalence_limit_cartesianSections_of_catInfinity,
    ``HigherToposTheory.isLimitDiagram_comp_iso_iff,
    ``HigherToposTheory.isLimitDiagram_oppositeCoconeDiagram_catInfinity_iff,
    ``HigherToposTheory.MarkedSSet.markedMapOverPrecomp_comp_postcomp,
    ``HigherToposTheory.MarkedSSet.markedSectionPullbackIso_naturality,
    ``HigherToposTheory.MarkedSSet.markedSectionRestriction_naturality,
    ``HigherToposTheory.LimitSectionCondition,
    ``HigherToposTheory.coneVertexEvaluation,
    ``HigherToposTheory.coneSectionRestriction,
    ``HigherToposTheory.limitSectionsNatIso,
    ``HigherToposTheory.limitSectionsNatIso_hom_app,
    ``HigherToposTheory.limitSectionCondition_of_isLimitDiagram,
    ``HigherToposTheory.coneSectionsFunctor_obj,
    ``HigherToposTheory.coneVertexSectionsFunctor_obj,
    ``HigherToposTheory.restrictedSectionsFunctor_obj,
    ``HigherToposTheory.coneSectionsFunctor_map,
    ``HigherToposTheory.coneVertexSectionsFunctor_map,
    ``HigherToposTheory.restrictedSectionsFunctor_map,
    ``HigherToposTheory.coneSectionsFunctor_map_eq,
    ``HigherToposTheory.coneVertexSectionsFunctor_map_eq,
    ``HigherToposTheory.restrictedSectionsFunctor_map_eq,
    ``HigherToposTheory.coneVertexEvaluation_app,
    ``HigherToposTheory.coneSectionRestriction_app,
    ``HigherToposTheory.limitValueToConeVertexSections,
    ``HigherToposTheory.categoricalEquivalences_limitValueToConeVertexSections,
    ``HigherToposTheory.limitConeFibration,
    ``HigherToposTheory.limitValueSectionsIso,
    ``HigherToposTheory.limitValueSectionsIso_hom,
    ``HigherToposTheory.limitCartesianSectionsIso]

-- Used for HTT 6.3.3.6 over an arbitrary simplicial set
example : List Lean.Name :=
  [``HigherToposTheory.markedAnodyne_rightConePointSection]
