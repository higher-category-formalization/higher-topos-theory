module

import HigherToposTheory

example : List Lean.Name :=
  [ ``HigherToposTheory.isInfinityTopos_tfae_isIndPresentableQuasicategory,
    ``HigherToposTheory.isInfinityTopos_tfae_isIndAccessible,
    ``HigherToposTheory.IsPresentableQuasicategory.isInfinityTopos_iff_universal_and_cartesianArrowPushouts ]
