module

import HigherToposTheory.Chapter6.GiraudTheoremCharacterizations

open HigherToposTheory

-- HTT Theorem 6.1.0.6 in literal form, and the first sentence of HTT Remark 6.1.3.11
example : List Lean.Name :=
  [``isInfinityTopos_tfae_isIndPresentableQuasicategory,
    ``isInfinityTopos_tfae_isIndAccessible,
    ``IsPresentableQuasicategory.isInfinityTopos_iff_universal_and_cartesianArrowPushouts]
