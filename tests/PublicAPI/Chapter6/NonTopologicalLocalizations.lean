module

import HigherToposTheory

-- NonTopologicalLocalizations (toward HTT Remark 6.1.0.7)
example : List Lean.Name :=
  [ ``HigherToposTheory.IsAccessibleLeftExactLocalization.of_restrict,
    ``HigherToposTheory.IsAccessibleLeftExactLocalization.exists_of_restrict,
    ``HigherToposTheory.invertedArrows_eq_of_isQuasicategoryLeftAdjoint,
    ``HigherToposTheory.IsTopologicalReflectiveSubcategory.isTopologicalLocalization,
    ``HigherToposTheory.IsAccessibleLeftExactLocalization.eq_top_of_isTopologicalLocalization,
    ``HigherToposTheory.infinityConnectiveEdgesOver,
    ``HigherToposTheory.hypercompleteObjectsOver,
    ``HigherToposTheory.hypercompleteObjectsOver_le,
    ``HigherToposTheory.isClosedUnderIsomorphisms_hypercompleteObjectsOver,
    ``HigherToposTheory.restrictObjectProperty_hypercompleteObjectsOver,
    ``HigherToposTheory.IsAccessibleLeftExactLocalization.exists_hypercompleteObjectsOver,
    ``HigherToposTheory.IsAccessibleLeftExactLocalization.factorization_hypercompleteObjectsOver,
    ``HigherToposTheory.hypercompleteObjectsOver_eq_of_hypercompletion_eq_top,
    ``HigherToposTheory.hypercompletion_eq_top_of_hypercompleteObjectsOver_eq,
    ``HigherToposTheory.IsAccessibleLeftExactLocalization.isTopological_hypercompleteObjectsOver_iff,
    ``HigherToposTheory.IsAccessibleLeftExactLocalization.not_isTopological_hypercompleteObjectsOver,
    ``HigherToposTheory.IsInfinityTopos.hypercompletion_eq_top_of_isTopologicalReflectiveSubcategory ]
