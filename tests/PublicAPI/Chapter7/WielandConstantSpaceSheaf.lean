module

import HigherToposTheory

open HigherToposTheory

example : List Lean.Name :=
  [``WielandProfiniteSite.singularCoverGroup_card,
    ``WielandProfiniteSite.deckCyclicEquiv,
    ``WielandProfiniteSite.constantDiagramMap_weak_iff_groupEquiv,
    ``WielandProfiniteSite.constantDeckDiagonal_isIso_refl,
    ``WielandProfiniteSite.constantDeckCone_family,
    ``WielandProfiniteSite.constantDeckCone_isLimit_iff,
    ``WielandProfiniteSite.ConstantDeckDiagonals,
    ``WielandProfiniteSite.constantDeckDiagonals_iff_cyclic,
    ``WielandProfiniteSite.circleConstantSpacePresheaf_mem_wielandInfinitySheaves,
    ``WielandProfiniteSite.circleConstantSpaceSheaf,
    ``WielandProfiniteSite.circleConstantSpaceSheaf_val,
    ``WielandProfiniteSite.circleLoopConstantSheafEdge,
    ``WielandProfiniteSite.circleLoopConstantSheafEdge_val]
