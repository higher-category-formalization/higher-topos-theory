module

import HigherToposTheory

open HigherToposTheory.DerivedHypercoverColimit

example : List Lean.Name :=
  [``splitInclusion, ``completedSplitInclusion_map, ``splitNerveInclusion,
    ``toKan_restrict_split, ``toSpaces_restrict_split, ``boundedToSplit_comp,
    ``smallToSplit_comp, ``toSpaces_restrict_small]
