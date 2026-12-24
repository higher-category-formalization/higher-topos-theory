module

import HigherToposTheory.Chapter6.UniversalColimitsClassifier
import HigherToposTheory.Chapter6.CartesianSectionDescent

open HigherToposTheory

example : List Lean.Name :=
  [``SmallColimitDescent.universalColimits_tfae,
    ``SmallColimitDescent.isLocalMorphismClass_univ_iff_hasCartesianArrowPushouts,
    ``SmallColimitDescent.universal_and_cartesianArrowPushouts_iff_isLocalMorphismClass_univ,
    ``ClassifiesCartesianFibration.preservesSmallColimits_of_descent,
    ``ClassifiesCartesianFibration.descent_of_preservesSmallColimits,
    ``CartesianSectionDescent.isColimitDiagram_comp_classifier,
    ``CartesianSectionDescent.isCartesianEdge_of_isColimitDiagram_comp_classifier]
