module

import HigherToposTheory

-- InfinityToposTruncationAmbient (HTT 5.5.6.18 for ∞-topoi in every ambient universe)
example : List Lean.Name :=
  [ ``HigherToposTheory.isReflectiveSubcategory_truncated_of_iso,
    ``HigherToposTheory.isReflectiveSubcategory_truncated_uliftFunctor,
    ``HigherToposTheory.IsInfinityTopos.isReflectiveSubcategory_truncated_anyUniverse ]
