module

import HigherToposTheory

open HigherToposTheory.HypercoverFiniteRefinement

example : List Lean.Name :=
  [``completedHypercoverPresheaf, ``completedHypercoverAugmentation,
    ``isFinal_completedHypercoverPresheaf, ``isIso_completedHypercoverAugmentation,
    ``projectedHypercoversAreFinal, ``representableSliceSection, ``representableSliceSection_app,
    ``representableSliceAugmentation, ``isPullback_representableSliceAugmentation,
    ``strictLocalAcyclic_representableSliceAugmentation, ``reflected_representableSliceAugmentation]
