module

import HigherToposTheory

open HigherToposTheory

example : List Lean.Name :=
  [``isLimitDiagram_coequalizer_selfPullback,
   ``AugmentedParallelPair.exists_coequalizerCone_augmentation_triangle,
   ``stableUnderCoequalizers_of_smallDensityCones,
   ``PresheafAmbient.hasZeroTruncationLimits,
   ``PresheafAmbient.hasSmallUniversalColimits,
   ``PresheafAmbient.hasDisjointCoproducts,
   ``PresheafAmbient.isEffectiveGroupoid,
   ``PresheafAmbient.isLeftExact_of_yoneda_of_liftedSpaces,
   ``PresheafAmbient.isLeftExact_of_yoneda_giraud,
   ``PresheafAmbient.isLeftExact_of_yoneda_native,
   ``isEffectiveGroupoid_ambientLift_spaces,
   ``hasDisjointCoproducts_ulift,
   ``isEffectiveGroupoid_printedPresheaves_original,
   ``hasDisjointCoproducts_printedPresheaves_original,
   ``originalArrowPushout]
