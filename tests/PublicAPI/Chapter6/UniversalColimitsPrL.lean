module

import HigherToposTheory

open HigherToposTheory

example : List Lean.Name :=
  [``isLimitDiagram_iff_isLimitDiagram_comp_of_reflectsEquivalences,
    ``isEquivalenceEdge_of_comp_subcomplex_ι,
    ``isEquivalenceEdge_of_comp_prL_ι,
    ``isLimitDiagram_prL_iff,
    ``isColimitDiagram_largePrLOp_iff,
    ``preservesSmallColimits_largePrLOp_iff,
    ``SmallColimitDescent.universalColimits_tfae_of_prLLimits]
