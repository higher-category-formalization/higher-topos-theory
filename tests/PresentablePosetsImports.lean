module

import HigherToposTheory.Chapter5.PresentablePosets

open HigherToposTheory

example : List Lean.Name :=
  [``isAccessibleQuasicategory_nerve_poset,
    ``exists_isColimitDiagram_nerve_iff_isLUB,
    ``isPresentableQuasicategory_nerve_iff_isLUB,
    ``isPresentableQuasicategory_ulift_nerve_iff_isLUB,
    ``isPresentableQuasicategory_nerve_ulift_iff_isLUB,
    ``isPresentableQuasicategory_nerve_completeLattice,
    ``exists_isLimitDiagram_nerve_iff_isGLB,
    ``admitsSmallLimits_nerve_iff_isGLB,
    ``isLimitDiagram_nerve_iff_isLUB_lowerBounds,
    ``isPresentableQuasicategory_nerve_iff_admitsSmallLimits,
    ``IsPresentableQuasicategory.admitsSmallLimits_nerve]
