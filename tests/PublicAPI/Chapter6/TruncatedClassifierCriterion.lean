module

import HigherToposTheory

open HigherToposTheory

-- HTT Theorem 6.4.1.5, (4) ⇔ (5) (Hub #4244)
example : List Lean.Name :=
  [``TruncatedClassifierCriterion.truncatedRelativelyCompactArrows_eq,
    ``TruncatedClassifierCriterion.truncatedArrows_eq_truncatedEdges,
    ``TruncatedClassifierCriterion.isPullbackStableArrowClass_truncatedRelativelyCompactArrows,
    ``TruncatedClassifierCriterion.isLocalMorphismClass_truncatedEdges_of_forall_diagram,
    ``TruncatedClassifierCriterion.isLocalMorphismClass_truncatedEdges_of_classifiers,
    ``TruncatedClassifierCriterion.isLocalMorphismClass_iff,
    ``SatisfiesSharpTruncatedClassifierCriterion,
    ``htt6415_five_imp_four,
    ``htt6415_four_imp_five,
    ``htt6415_four_iff_five,
    ``htt6415_four_imp_five_of_pullbackClosed,
    ``htt6415_four_iff_five_of_pullbackClosed,
    ``htt6415_four_iff_sharpFive]
