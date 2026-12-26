module

import HigherToposTheory

open HigherToposTheory

-- Comparison of the local-class predicates; HTT Proposition 6.4.4.7 (Hub #4244)
example : List Lean.Name :=
  [``TruncatedLocalClasses.isCoproductStableArrowClass_iff_isStableUnderSmallCoproducts,
    ``TruncatedLocalClasses.truncatedSubcategory_isLocalMorphismClass_iff_coproductAndPushoutDescent,
    ``TruncatedLocalClasses.isLocalArrowClass_iff_coproductAndPushoutDescent,
    ``TruncatedLocalClasses.truncatedSubcategory_isLocalMorphismClass_iff,
    ``TruncatedLocalClasses.isLocalArrowClass_iff,
    ``TruncatedLocalClasses.isLocalArrowClass_iff_truncatedSubcategory,
    ``TruncatedLocalClasses.truncatedSubcategory_isLocalMorphismClass_iff_localMorphismClasses,
    ``TruncatedLocalClasses.isLocalArrowClass_iff_localMorphismClasses,
    ``TruncatedLocalClasses.proposition_6_4_4_7_isLocalMorphismClass,
    ``TruncatedLocalClasses.proposition_6_4_4_7_top_isLocalMorphismClass,
    ``TruncatedLocalClasses.proposition_6_4_4_7_nTopos_isLocalMorphismClass]
