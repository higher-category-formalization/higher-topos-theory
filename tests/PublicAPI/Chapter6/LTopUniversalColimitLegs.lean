module

import HigherToposTheory

-- LTopUniversalColimitLegs (toward HTT Remark 6.3.5.24)
example : List Lean.Name :=
  [``HigherToposTheory.LTopUniversalColimitLegs.hasSmallColimitDescent_of_isInfinityTopos,
    ``HigherToposTheory.LTopUniversalColimitLegs.hasSmallColimitDescent_largeSheaves,
    ``HigherToposTheory.LTopUniversalColimitLegs.hasSmallColimitDescent_largeSheaves_small,
    ``HigherToposTheory.LTopUniversalColimitLegs.preservesSmallColimits_largeGeometricMorphism_inverseImage,
    ``HigherToposTheory.LTopUniversalColimitLegs.preservesSmallColimits_largeGeometricMorphism_inverseImage_small,
    ``HigherToposTheory.LTopUniversalColimitLegs.lTopBaseChangeTransformation,
    ``HigherToposTheory.LTopUniversalColimitLegs.lTopBaseChangeTransformation_target,
    ``HigherToposTheory.LTopUniversalColimitLegs.lTopBaseChangeTransformation_sourceFunctor,
    ``HigherToposTheory.LTopUniversalColimitLegs.lTopBaseChangeTransformation_targetFunctor,
    ``HigherToposTheory.LTopUniversalColimitLegs.uncurry_comp_lTopBaseChangeTransformation,
    ``HigherToposTheory.LTopUniversalColimitLegs.isUniversalAt_lTopBaseChangeTransformation_iff,
    ``HigherToposTheory.LTopUniversalColimitLegs.lTopBaseChangeFamily,
    ``HigherToposTheory.LTopUniversalColimitLegs.isUniversal_lTopBaseChangeFamily_iff,
    ``HigherToposTheory.LTopUniversalColimitLegs.isCartesianTransformation_lTopBaseChange_of_universalEdges,
    ``HigherToposTheory.LTopUniversalColimitLegs.isPullbackSquare_inducedLTopSquare_colimitLeg,
    ``HigherToposTheory.LTopUniversalColimitLegs.isUniversalLTopSheafMorphism_colimitLeg_of_restrictions_colimit,
    ``HigherToposTheory.LTopUniversalColimitLegs.isUniversalLTopSheafMorphism_colimitLeg_of_restrictions_colimit_small,
    ``HigherToposTheory.LTopUniversalColimitLegs.isUniversalLTopSheafMorphism_colimitLeg,
    ``HigherToposTheory.LTopUniversalColimitLegs.isUniversalLTopSheafMorphism_colimitLeg_small]
