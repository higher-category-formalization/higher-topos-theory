import HigherToposTheory

open HigherToposTheory.EtaleSchemeComponents

example : List Lean.Name :=
  [``coproductRestriction_bijective_on_connected, ``splitLevelsToRealized,
    ``realizedSplitMatching_surjective, ``realizedSplitMatching_cover,
    ``realizedSplitAugmentationZero_surjective,
    ``realizedSplitAugmentationZero]
