module

import HigherToposTheory

open HigherToposTheory.HypercoverFiniteRefinement

example : List Lean.Name :=
  [``completedHypercoverPresheaf, ``completedHypercoverAugmentation,
    ``isFinal_completedHypercoverPresheaf, ``isIso_completedHypercoverAugmentation, ``projectedHypercoversAreFinal]
