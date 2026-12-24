module

import HigherToposTheory.Chapter6.LocalClassesEffectiveEpimorphisms

open HigherToposTheory

example : List Lean.Name :=
  [``IsCoproductStableArrowClass,
    ``IsCartesianPushoutStableArrowClass,
    ``IsLocalMorphismClass,
    ``IsCartesianColimitStableArrowClass,
    ``DescendsAlongEffectiveEpimorphisms,
    ``IsInfinityTopos.isLocalMorphismClass_iff_isCartesianColimitStable,
    ``IsInfinityTopos.isLocalMorphismClass_iff_descendsAlongEffectiveEpimorphisms,
    ``LocalMorphismClasses.stableUnderColimitsOfShape_of_pushouts_coproducts,
    ``LocalMorphismClasses.stableUnderColimitsOfShape_iff_cones,
    ``LocalMorphismClasses.isCartesianColimitStable_of_isLocal,
    ``LocalMorphismClasses.isLocal_of_isCartesianColimitStable,
    ``LocalMorphismClasses.isCartesianColimitStable_of_descends,
    ``LocalMorphismClasses.descends_of_isCartesianColimitStable]
