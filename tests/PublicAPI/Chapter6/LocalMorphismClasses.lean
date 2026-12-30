module

import HigherToposTheory

open HigherToposTheory

-- LocalMorphismClasses and Compatibility bridge (HTT Definition 6.1.3.8, Lemma 6.1.3.7(3), Prop 6.2.3.14)
example : List Lean.Name :=
  [``LocalMorphismClasses.equivalenceArrows,
    ``LocalMorphismClasses.IsColimitDescentArrowClass,
    ``LocalMorphismClasses.IsLocalMorphismClass,
    ``LocalMorphismClasses.IsArrowClassCartesianConeColimit,
    ``LocalMorphismClasses.IsStableUnderSmallCoproducts,
    ``LocalMorphismClasses.IsStableUnderCartesianArrowPushouts,
    ``LocalMorphismClasses.IsCoproductAndPushoutDescentArrowClass,
    ``LocalMorphismClasses.isLocalMorphismClass_iff_arrowClassCartesianConeColimit,
    ``LocalMorphismClasses.isLocalMorphismClass_iff_coproductAndPushoutDescent,
    ``LocalMorphismClasses.isLocalMorphismClass_equivalenceArrows,
    ``LocalMorphismClasses.IsLocalMorphismClass.mem_iff_of_homotopyCategory_iso,
    ``LocalMorphismClasses.IsLocalMorphismClass.sInter,
    ``LocalMorphismClasses.IsLocalMorphismClass.iInter,
    ``LocalMorphismClasses.IsLocalMorphismClass.inter,
    ``LocalMorphismClasses.IsLocalMorphismClass.preimage_of_descent,
    ``LocalMorphismClasses.IsLocalMorphismClass.preimage_of_isLeftExact,
    ``LocalMorphismClasses.IsLocalMorphismClass.preimage_of_isInverseImageFunctor,
    ``LocalMorphismClasses.IsLocalMorphismClass.preimage_geometricMorphism,
    ``LocalMorphismClasses.IsLocalMorphismClass.preimage_of_reflectsPullbacks,
    ``LocalMorphismClasses.isLocalMorphismClass_univ_spaces,
    ``LocalMorphismClasses.isCartesianColimitStableArrowClass_iff_isColimitDescentArrowClass,
    ``LocalMorphismClasses.isCoproductStableArrowClass_iff_isStableUnderSmallCoproducts,
    ``LocalMorphismClasses.isCartesianPushoutStableArrowClass_iff_isStableUnderCartesianArrowPushouts,
    ``LocalMorphismClasses.rootIsLocalMorphismClass_iff_coproductAndPushoutDescent,
    ``LocalMorphismClasses.rootIsLocalMorphismClass_iff_isLocalMorphismClass,
    ``LocalMorphismClasses.rootIsLocalMorphismClass_iff_isCartesianColimitStable,
    ``IsInfinityTopos.rootIsLocalMorphismClass_iff_localMorphismClasses,
    ``IsInfinityTopos.localMorphismClasses_isLocalMorphismClass_iff_descendsAlongEffectiveEpimorphisms]
